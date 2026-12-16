module

public import RicciVerification.L1AffineBoundaryLocalization
public import RicciVerification.L1OrientedPlaneStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual lattice concentration near a characteristic center.

Author: primary Codex AI. The signed affine expansion and boundary packing
are reused from the separately credited owned L1AffinePhaseStability and
L1RegularBoundaryPacking suppliers; the actual characteristic-center signs
are those of L1OrientedPlaneStability. These imported bodies are not claimed
as new work or independently re-reviewed here. Canonical absolute-value,
finite-sum, cast and proof-producing ordered-ring APIs retain the pinned
Lean/Mathlib contributors' Apache 2.0 notices, including Johannes Hoelzl's
finite absolute-sum inequality. No numerical native trust is used.

If two actual integer H5 points have all four horizontal coordinates within
s of the SAME real characteristic center, and both affine residuals are at
most |gamma|*s^2, their relative point lies in the ACTUAL integerBox(4s).
Consequently their actual word separation is at most 56s. Combining this
with already proved regularity and separated-boundary packing gives a
fifth-power concentration bound for any actual separated boundary subset.
The plane is explicitly nonvertical. This lemma does not assert that an
arbitrary approximating plane has a nearby characteristic center, nor that
all boundary points satisfy the tube conditions. Prevalence, stopping
regions, and the full NY inequality remain separate obligations. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1CharacteristicTube
noncomputable section
open Lattice L1Perimeter L1OrientedPlaneStability
attribute [local instance] Classical.propDecidable

def InTube (alpha beta : Fin 2 → ℝ) (gamma d s : ℝ) (p : Point 2) : Prop :=
  (∀j, |(p.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j| ≤ s ∧
    |(p.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j| ≤ s) ∧
  |symmetricAffineValue alpha beta gamma d p| ≤ |gamma| * s^2

theorem difference_bound {a b c s : ℝ} (ha : |a-c| ≤ s) (hb : |b-c| ≤ s) :
    |b-a| ≤ 2*s := by
  calc
    |b-a|=|(b-c)-(a-c)| := by congr 1 <;> ring
    _ ≤ |b-c|+|a-c| := abs_sub _ _
    _ ≤ s+s := add_le_add hb ha
    _=2*s := by ring

theorem relative_x {a b : Point 2} (j : Fin 2) :
    ((a⁻¹*b).x j : ℝ)=(b.x j : ℝ)-(a.x j : ℝ) := by
  simp only [mul_x,inv_x]
  push_cast
  ring

theorem relative_y {a b : Point 2} (j : Fin 2) :
    ((a⁻¹*b).y j : ℝ)=(b.y j : ℝ)-(a.y j : ℝ) := by
  simp only [mul_y,inv_y]
  push_cast
  ring

theorem tube_horizontal_difference (alpha beta : Fin 2 → ℝ) (gamma d s : ℝ)
    {a b : Point 2} (ha : InTube alpha beta gamma d s a)
    (hb : InTube alpha beta gamma d s b) (j : Fin 2) :
    |((a⁻¹*b).x j : ℝ)| ≤ 2*s ∧ |((a⁻¹*b).y j : ℝ)| ≤ 2*s := by
  rw [relative_x,relative_y]
  exact ⟨difference_bound (ha.1 j).1 (hb.1 j).1,
    difference_bound (ha.1 j).2 (hb.1 j).2⟩

/-- Exact signed central displacement about the actual characteristic center. -/
theorem relative_central_identity (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hg : gamma≠0) (a b : Point 2) :
    gamma*((doubledSymmetricZ (a⁻¹*b) : ℝ)/2)=
      symmetricAffineValue alpha beta gamma d b-symmetricAffineValue alpha beta gamma d a+
      gamma/2*(∑j : Fin 2,
        (((a.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j)*((a⁻¹*b).x j : ℝ)-
        ((a.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j)*((a⁻¹*b).y j : ℝ))) := by
  have h := symmetricAffineValue_mul_sub alpha beta gamma d a (a⁻¹*b)
  simp only [mul_inv_cancel_left] at h
  simp only [Fin.sum_univ_two,characteristicCenter] at h ⊢
  field_simp [hg] at h ⊢
  linear_combination -h

theorem tube_cross_bound (alpha beta : Fin 2 → ℝ) (gamma d s : ℝ) (hs : 0 ≤ s)
    {a b : Point 2} (ha : InTube alpha beta gamma d s a)
    (hb : InTube alpha beta gamma d s b) :
    |∑j : Fin 2,
      (((a.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j)*((a⁻¹*b).x j : ℝ)-
      ((a.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j)*((a⁻¹*b).y j : ℝ))| ≤ 8*s^2 := by
  have hp (u v : ℝ) (hu : |u| ≤ s) (hv : |v| ≤ 2*s) : |u*v| ≤ 2*s^2 := by
    rw [abs_mul]
    calc
      _ ≤ s*(2*s) := mul_le_mul hu hv (abs_nonneg _) hs
      _=2*s^2 := by ring
  calc
    _ ≤ ∑j : Fin 2,|((a.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j)*((a⁻¹*b).x j : ℝ)-
        ((a.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j)*((a⁻¹*b).y j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_j : Fin 2,(4*s^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hx := (tube_horizontal_difference alpha beta gamma d s ha hb j).1
      have hy := (tube_horizontal_difference alpha beta gamma d s ha hb j).2
      exact (abs_sub _ _).trans
        ((add_le_add (hp _ _ (ha.1 j).2 hx) (hp _ _ (ha.1 j).1 hy)).trans (by ring_nf; exact le_rfl))
    _=8*s^2 := by simp; ring

theorem tube_symmetric_central_bound (alpha beta : Fin 2 → ℝ) (gamma d s : ℝ)
    (hg : gamma≠0) (hs : 0 ≤ s) {a b : Point 2}
    (ha : InTube alpha beta gamma d s a) (hb : InTube alpha beta gamma d s b) :
    |(doubledSymmetricZ (a⁻¹*b) : ℝ)/2| ≤ 6*s^2 := by
  have hc := tube_cross_bound alpha beta gamma d s hs ha hb
  have hF : |symmetricAffineValue alpha beta gamma d b-symmetricAffineValue alpha beta gamma d a| ≤
      2*|gamma| * s^2 := by
    exact (abs_sub _ _).trans ((add_le_add hb.2 ha.2).trans (by ring_nf; exact le_rfl))
  have hmul : |gamma| * |(doubledSymmetricZ (a⁻¹*b) : ℝ)/2| ≤ |gamma| * (6*s^2) := by
    rw [←abs_mul,relative_central_identity alpha beta gamma d hg a b]
    calc
      _ ≤ |symmetricAffineValue alpha beta gamma d b-symmetricAffineValue alpha beta gamma d a|+
          |gamma/2*(∑j : Fin 2,
            (((a.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j)*((a⁻¹*b).x j : ℝ)-
            ((a.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j)*((a⁻¹*b).y j : ℝ)))| := abs_add_le _ _
      _ ≤ 2*|gamma| * s^2+(|gamma|/2)*(8*s^2) := by
        apply add_le_add hF
        rw [abs_mul,abs_div]
        rw [abs_of_pos (by norm_num : (0 : ℝ)<2)]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      _=|gamma| * (6*s^2) := by ring
  exact le_of_mul_le_mul_left hmul (abs_pos.mpr hg)

theorem tube_raw_central_bound (alpha beta : Fin 2 → ℝ) (gamma d s : ℝ)
    (hg : gamma≠0) (hs : 0 ≤ s) {a b : Point 2}
    (ha : InTube alpha beta gamma d s a) (hb : InTube alpha beta gamma d s b) :
    |((a⁻¹*b).z : ℝ)| ≤ 10*s^2 := by
  let h := a⁻¹*b
  have hh (j : Fin 2) := tube_horizontal_difference alpha beta gamma d s ha hb j
  have hp (j : Fin 2) : |(h.x j : ℝ)*(h.y j : ℝ)| ≤ 4*s^2 := by
    rw [abs_mul]
    calc
      _ ≤ (2*s)*(2*s) := mul_le_mul (hh j).1 (hh j).2 (abs_nonneg _) (by positivity)
      _=4*s^2 := by ring
  have hsum : |∑j : Fin 2,(h.x j : ℝ)*(h.y j : ℝ)| ≤ 8*s^2 := by
    calc
      _ ≤ ∑j : Fin 2,|(h.x j : ℝ)*(h.y j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_j : Fin 2,(4*s^2) := Finset.sum_le_sum (fun j _ => hp j)
      _=8*s^2 := by simp; ring
  have hid : (h.z : ℝ)=(doubledSymmetricZ h : ℝ)/2+
      (∑j : Fin 2,(h.x j : ℝ)*(h.y j : ℝ))/2 := by
    simp only [doubledSymmetricZ,Fin.sum_univ_two]
    push_cast
    ring
  change |(h.z : ℝ)| ≤ 10*s^2
  rw [hid]
  calc
    _ ≤ |(doubledSymmetricZ h : ℝ)/2|+|(∑j : Fin 2,(h.x j : ℝ)*(h.y j : ℝ))/2| := abs_add_le _ _
    _ ≤ 6*s^2+(8*s^2)/2 := by
      apply add_le_add (tube_symmetric_central_bound alpha beta gamma d s hg hs ha hb)
      rw [abs_div]
      rw [abs_of_pos (by norm_num : (0 : ℝ)<2)]
      exact div_le_div_of_nonneg_right hsum (by norm_num)
    _=10*s^2 := by ring

theorem tube_relative_mem_integerBox (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hg : gamma≠0) (s : ℕ) {a b : Point 2}
    (ha : InTube alpha beta gamma d (s : ℝ) a)
    (hb : InTube alpha beta gamma d (s : ℝ) b) : a⁻¹*b∈integerBox 2 (4*s) := by
  apply (mem_integerBox _).mpr
  have hx (j : Fin 2) : |((a⁻¹*b).x j : ℝ)| ≤ ((4*s : ℕ) : ℝ) := by
    have h := (tube_horizontal_difference alpha beta gamma d (s : ℝ) ha hb j).1
    push_cast
    nlinarith [show (0 : ℝ) ≤ s by positivity]
  have hy (j : Fin 2) : |((a⁻¹*b).y j : ℝ)| ≤ ((4*s : ℕ) : ℝ) := by
    have h := (tube_horizontal_difference alpha beta gamma d (s : ℝ) ha hb j).2
    push_cast
    nlinarith [show (0 : ℝ) ≤ s by positivity]
  have hz : |((a⁻¹*b).z : ℝ)| ≤ (((4*s : ℕ) : ℝ))^2 := by
    have h := tube_raw_central_bound alpha beta gamma d (s : ℝ) hg (by positivity) ha hb
    push_cast
    nlinarith [sq_nonneg (s : ℝ)]
  exact ⟨fun j => by exact_mod_cast hx j,fun j => by exact_mod_cast hy j,by exact_mod_cast hz⟩

theorem tube_mem_leftWordBall (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hg : gamma≠0) {s : ℕ} (hs : 1 ≤ s) {a b : Point 2}
    (ha : InTube alpha beta gamma d (s : ℝ) a)
    (hb : InTube alpha beta gamma d (s : ℝ) b) : b∈leftWordBall a (56*s) := by
  apply (mem_leftWordBall a b).mpr
  simpa only [show 14*(4*s)=56*s by omega] using
    integerBox_mem_wordBall (show 1 ≤ 4*s by omega)
      (tube_relative_mem_integerBox alpha beta gamma d hg s ha hb)

/-- A true fifth-power packing bound for resolved boundary points in the tube. -/
theorem sourceRegularThrough_tube_boundary_packing
    {A S : Finset (Point 2)} {B N s u : ℕ}
    (hreg : SourceRegularThrough A B N) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hN : 56*s+u ≤ N) (alpha beta : Fin 2 → ℝ) (gamma d : ℝ) (hg : gamma≠0)
    (htube : ∀p∈S,InTube alpha beta gamma d (s : ℝ) p)
    (hsep : WordSeparated u S)
    (hcross : ∀p∈S,p∈A ∧ ∃step : Letter 2,p*step.value∉A) :
    S.card*u^5 ≤ B^10*(56*s+u)^5 := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨a,ha⟩ := he
    exact sourceRegularThrough_boundary_packing hreg a hu hN
      (fun p hp => tube_mem_leftWordBall alpha beta gamma d hg hs (htube a ha) (htube p hp))
      hsep hcross
  · have hS : S=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [hS]

end
end RicciVerification.L1CharacteristicTube

#print axioms RicciVerification.L1CharacteristicTube.InTube
#print axioms RicciVerification.L1CharacteristicTube.difference_bound
#print axioms RicciVerification.L1CharacteristicTube.relative_x
#print axioms RicciVerification.L1CharacteristicTube.relative_y
#print axioms RicciVerification.L1CharacteristicTube.tube_horizontal_difference
#print axioms RicciVerification.L1CharacteristicTube.relative_central_identity
#print axioms RicciVerification.L1CharacteristicTube.tube_cross_bound
#print axioms RicciVerification.L1CharacteristicTube.tube_symmetric_central_bound
#print axioms RicciVerification.L1CharacteristicTube.tube_raw_central_bound
#print axioms RicciVerification.L1CharacteristicTube.tube_relative_mem_integerBox
#print axioms RicciVerification.L1CharacteristicTube.tube_mem_leftWordBall
#print axioms RicciVerification.L1CharacteristicTube.sourceRegularThrough_tube_boundary_packing
