module

public import RicciVerification.LatticeCoarseRepresentatives
public import RicciVerification.L1MeanPoincare
public import RicciVerification.L1CutTranslation
public import Mathlib.Analysis.Normed.Module.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Actual finite LEFT H5 coarse-cell averaging.
This newly authored, UNEXECUTED mathematical_review AI draft was saved
with explicit primary-agent authorization. Its author participated in the
upstream cell and averaging planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

The finite-average subtraction proof is adapted directly from the owned
L1MeanPoincare.wordBallMean_norm_sub_le proof, not assumed as a premise.
The translated two-ball proof adapts the owned actual signed-word
two_ball_l1_poincare theorem and L1CutTranslation energy identity.
Canonical finite sums, scalar/norm inequalities and proof-producing tactics
retain their pinned Mathlib/Lean original authorship and Apache2 attribution.
Only finite sums are used: the real normed target need not be complete.
No overlap supplier, full compactness, phase classification or NY endpoint
is assumed or asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
open scoped BigOperators

namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- The actual finite cell is a LEFT translate in the source group. -/
def coarseCell (a : Point 2) (k : ℕ) : Finset (Point 2) :=
  (coarseRepresentatives 2 k).map (Equiv.mulLeft a).toEmbedding

theorem coarseCell_card (a : Point 2) (k : ℕ) :
    (coarseCell a k).card=k^6 := by
  unfold coarseCell
  rw [Finset.card_map,coarseRepresentatives_card]

theorem coarseCell_card_real (a : Point 2) (k : ℕ) :
    ((coarseCell a k).card : ℝ)=(k : ℝ)^6 := by
  rw [coarseCell_card,Nat.cast_pow]

theorem coarseCell_subset_leftWordBall {k : ℕ} (hk : 1≤k)
    (a : Point 2) : coarseCell a k⊆leftWordBall a (14*k) :=
  coarseRepresentatives_left_subset hk a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual finite vector average, defined even at k=0.
All approximation theorems below require k>=1. -/
def coarseCellMean (F : Point 2 → E) (a : Point 2) (k : ℕ) : E :=
  ((coarseCell a k).card : ℝ)⁻¹ • ∑ y ∈ coarseCell a k,F y

/-- Finite mean subtraction proved from scalar cancellation and the
canonical finite-sum norm triangle inequality. No completeness is used. -/
theorem finiteMean_norm_sub_le {X : Type*} [DecidableEq X]
    (S : Finset X) (F : X → E) (hN : 0<(S.card : ℝ)) (x : X) :
    ‖F x-(S.card : ℝ)⁻¹ • ∑ y ∈ S,F y‖ ≤
      (S.card : ℝ)⁻¹ * ∑ y ∈ S,‖F x-F y‖ := by
  have hconst : (∑ _y ∈ S,F x)=(S.card : ℝ) • F x := by
    rw [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ]
  have he :
      F x-(S.card : ℝ)⁻¹ • ∑ y ∈ S,F y =
        (S.card : ℝ)⁻¹ • ∑ y ∈ S,(F x-F y) := by
    rw [Finset.sum_sub_distrib,hconst,smul_sub,smul_smul,
      inv_mul_cancel₀ hN.ne',one_smul] <;> rfl
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (inv_nonneg.mpr hN.le)

theorem coarseCellMean_norm_sub_le (F : Point 2 → E)
    (a : Point 2) {k : ℕ} (hk : 1≤k) (x : Point 2) :
    ‖F x-coarseCellMean F a k‖ ≤
      ((k : ℝ)^6)⁻¹ * ∑ y ∈ coarseCell a k,‖F x-F y‖ := by
  have hkR : (0 : ℝ)<k := by
    exact_mod_cast (show 0<k by omega)
  have hN : (0 : ℝ)<(coarseCell a k).card := by
    rw [coarseCell_card_real]
    exact pow_pos hkR 6
  simpa only [coarseCellMean,coarseCell_card_real] using
    finiteMean_norm_sub_le (coarseCell a k) F hN x

/-- The true denominator is exactly k to the sixth power. -/
theorem coarseCellMean_sum_norm_sub_le (F : Point 2 → E)
    (a : Point 2) {k : ℕ} (hk : 1≤k) :
    (∑ x ∈ coarseCell a k,‖F x-coarseCellMean F a k‖) ≤
      ((k : ℝ)^6)⁻¹ *
        ∑ y ∈ coarseCell a k,∑ x ∈ coarseCell a k,‖F x-F y‖ := by
  calc
    _ ≤ ∑ x ∈ coarseCell a k,((k : ℝ)^6)⁻¹ *
          ∑ y ∈ coarseCell a k,‖F x-F y‖ :=
      Finset.sum_le_sum fun x _ => coarseCellMean_norm_sub_le F a hk x
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_comm]

/-- Both actual cell sums enlarge to the actual radius-14k ball,
using only nonnegative summands and the proved cell containment. -/
theorem coarseCell_double_sum_le_ball (F : Point 2 → E)
    (a : Point 2) {k : ℕ} (hk : 1≤k) :
    (∑ y ∈ coarseCell a k,∑ x ∈ coarseCell a k,‖F x-F y‖) ≤
      ∑ y ∈ leftWordBall a (14*k),
        ∑ x ∈ leftWordBall a (14*k),‖F x-F y‖ := by
  have hsub := coarseCell_subset_leftWordBall hk a
  calc
    _ ≤ ∑ y ∈ coarseCell a k,
          ∑ x ∈ leftWordBall a (14*k),‖F x-F y‖ := by
      apply Finset.sum_le_sum
      intro y _hy
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _hx _hnot => norm_nonneg _)
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun y _hy _hnot =>
          Finset.sum_nonneg fun x _hx => norm_nonneg _)

/-- Actual two-ball source traffic after LEFT translation; all radii
and energies are retained and no approximate invariance is assumed. -/
theorem coarse_left_two_ball_l1_poincare {m : ℕ}
    (F : Point m → E) (a : Point m) (A B : ℕ) :
    (∑ y ∈ leftWordBall a B,∑ x ∈ leftWordBall a A,‖F x-F y‖) ≤
      (wordBallCard m (A+B) : ℝ)*(A+B : ℕ)*
        leftHorizontalEnergy F a (A+2*B) := by
  rw [leftHorizontalEnergy_eq]
  simp only [leftWordBall,Finset.sum_map,Equiv.toEmbedding_apply]
  change
    (∑ y ∈ wordBallFinset m B,∑ x ∈ wordBallFinset m A,
      ‖F (a*x)-F (a*y)‖) ≤ _
  exact two_ball_l1_poincare (fun x => F (a*x)) A B

/-- Exact unnormalized source count at 28k and edge starts at 42k. -/
theorem coarseCellMean_sum_poincare (F : Point 2 → E)
    (a : Point 2) {k : ℕ} (hk : 1≤k) :
    (∑ x ∈ coarseCell a k,‖F x-coarseCellMean F a k‖) ≤
      ((k : ℝ)^6)⁻¹ * (wordBallCard 2 (28*k) : ℝ) *
        (28*k : ℕ) * leftHorizontalEnergy F a (42*k) := by
  have hkR : (0 : ℝ)<k := by
    exact_mod_cast (show 0<k by omega)
  have hInv : 0≤((k : ℝ)^6)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg hkR.le 6)
  have hp := coarse_left_two_ball_l1_poincare F a (14*k) (14*k)
  simp only [show 14*k+14*k=28*k by omega,
    show 14*k+2*(14*k)=42*k by omega] at hp
  calc
    _ ≤ ((k : ℝ)^6)⁻¹ *
          ∑ y ∈ coarseCell a k,∑ x ∈ coarseCell a k,‖F x-F y‖ :=
      coarseCellMean_sum_norm_sub_le F a hk
    _ ≤ ((k : ℝ)^6)⁻¹ *
          ∑ y ∈ leftWordBall a (14*k),
            ∑ x ∈ leftWordBall a (14*k),‖F x-F y‖ :=
      mul_le_mul_of_nonneg_left
        (coarseCell_double_sum_le_ball F a hk) hInv
    _ ≤ ((k : ℝ)^6)⁻¹ *
          ((wordBallCard 2 (28*k) : ℝ)*(28*k : ℕ)*
            leftHorizontalEnergy F a (42*k)) :=
      mul_le_mul_of_nonneg_left hp hInv
    _ = _ := by ring

/-- One literal coefficient, independent of the target, map, anchor
and every positive integer scale. No CompleteSpace assumption occurs. -/
theorem source_coarse_cell_mean_poincare (F : Point 2 → E)
    (a : Point 2) {k : ℕ} (hk : 1≤k) :
    (∑ x ∈ coarseCell a k,‖F x-coarseCellMean F a k‖) ≤
      (3^5*28^7 : ℝ)*(k : ℝ)*leftHorizontalEnergy F a (42*k) := by
  have hkR : (0 : ℝ)<k := by
    exact_mod_cast (show 0<k by omega)
  have hInv : 0≤((k : ℝ)^6)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg hkR.le 6)
  have h28 : (0 : ℝ)≤28*(k : ℝ) := by positivity
  have hE0 : 0≤leftHorizontalEnergy F a (42*k) := by
    rw [leftHorizontalEnergy_eq]
    exact wordHorizontalEnergy_nonneg _ _
  have hcardNat :
      wordBallCard 2 (28*k)≤3^5*(28*k)^6 := by
    simpa using wordBallCard_upper_power 2 (28*k) (by omega)
  have hcard :
      (wordBallCard 2 (28*k) : ℝ)≤
        (3 : ℝ)^5*(28*(k : ℝ))^6 := by
    exact_mod_cast hcardNat
  calc
    _ ≤ ((k : ℝ)^6)⁻¹ * (wordBallCard 2 (28*k) : ℝ) *
          (28*k : ℕ) * leftHorizontalEnergy F a (42*k) :=
      coarseCellMean_sum_poincare F a hk
    _ ≤ ((k : ℝ)^6)⁻¹ *
          ((3 : ℝ)^5*(28*(k : ℝ))^6) *
          (28*(k : ℝ)) * leftHorizontalEnergy F a (42*k) := by
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard hInv) h28) hE0
    _ = _ := by
      field_simp [hkR.ne'] <;> ring

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.coarseCell
#print axioms RicciVerification.L1Perimeter.coarseCell_card
#print axioms RicciVerification.L1Perimeter.coarseCell_card_real
#print axioms RicciVerification.L1Perimeter.coarseCell_subset_leftWordBall
#print axioms RicciVerification.L1Perimeter.coarseCellMean
#print axioms RicciVerification.L1Perimeter.finiteMean_norm_sub_le
#print axioms RicciVerification.L1Perimeter.coarseCellMean_norm_sub_le
#print axioms RicciVerification.L1Perimeter.coarseCellMean_sum_norm_sub_le
#print axioms RicciVerification.L1Perimeter.coarseCell_double_sum_le_ball
#print axioms RicciVerification.L1Perimeter.coarse_left_two_ball_l1_poincare
#print axioms RicciVerification.L1Perimeter.coarseCellMean_sum_poincare
#print axioms RicciVerification.L1Perimeter.source_coarse_cell_mean_poincare