module

public import RicciVerification.L1IntegerBoxVertical
public import RicciVerification.L1MinProfile
public import RicciVerification.L1CutVerticalVector
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine all-scale weighted vertical perimeter for actual finite H5
coordinate boxes, and their genuine left translates. The actual cut
boundary is bounded by the proved two-sheet min profile; the numerical
series uses the attributed Mathlib reciprocal-square bound. This is the
integer-box ingredient analogous to NY Lemma59, not the arbitrary-cut NY
theorem. No geometric or vertical-perimeter conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Actual weighted vertical perimeter of a genuine source box has the
correct homogeneous R^5 bound, uniformly in EVERY finite truncation. -/
theorem integerBox_vertical_perimeter_bound {r : ℕ} (hr : 1 ≤ r) (K : ℕ) :
    ‖cutVerticalVector (integerBox 2 r) K‖ ≤ 486*(r : ℝ)^5 := by
  let N := 2*r^2+1
  have hTerm (k : ℕ) (hk : k ∈ Finset.Ioc 0 K) :
      (rightBoundaryCard (integerBox 2 r) (central 2 (k : ℤ)) : ℝ)^2/(k : ℝ)^2 ≤
        4*(2*(r : ℝ)+1)^8*minProfileTerm N k := by
    have hb : (rightBoundaryCard (integerBox 2 r) (central 2 (k : ℤ)) : ℝ) ≤
        2*(2*(r : ℝ)+1)^4*(((min k N : ℕ) : ℝ)) := by
      exact_mod_cast integerBox_central_boundary_le r k
    have hb0 : (0 : ℝ) ≤ (rightBoundaryCard (integerBox 2 r) (central 2 (k : ℤ)) : ℝ) := Nat.cast_nonneg _
    have hRight0 : 0 ≤ 2*(2*(r : ℝ)+1)^4*(((min k N : ℕ) : ℝ)) := by positivity
    have hs := (sq_le_sq₀ hb0 hRight0).mpr hb
    calc
      _ ≤ (2*(2*(r : ℝ)+1)^4*(((min k N : ℕ) : ℝ)))^2/(k : ℝ)^2 :=
        div_le_div_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by unfold minProfileTerm;ring
  have hPartial := min_profile_weight_partial_bound N K
  have hBase : ‖cutVerticalVector (integerBox 2 r) K‖^2 ≤
      12*(2*(r : ℝ)+1)^8*(N : ℝ) := by
    rw [cutVerticalVector_norm_sq]
    calc
      _ ≤ ∑ k ∈ Finset.Ioc 0 K, 4*(2*(r : ℝ)+1)^8*minProfileTerm N k :=
        Finset.sum_le_sum hTerm
      _ = 4*(2*(r : ℝ)+1)^8*∑ k ∈ Finset.Ioc 0 K, minProfileTerm N k := by rw [Finset.mul_sum]
      _ ≤ 4*(2*(r : ℝ)+1)^8*(3*(N : ℝ)) := mul_le_mul_of_nonneg_left hPartial (by positivity)
      _ = _ := by ring
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hHor : 2*(r : ℝ)+1 ≤ 3*(r : ℝ) := by linarith
  have hN : (N : ℝ) ≤ 3*(r : ℝ)^2 := by
    dsimp [N]
    push_cast
    nlinarith [sq_nonneg ((r : ℝ)-1)]
  have hSq : ‖cutVerticalVector (integerBox 2 r) K‖^2 ≤ (486*(r : ℝ)^5)^2 := by
    calc
      _ ≤ 12*(2*(r : ℝ)+1)^8*(N : ℝ) := hBase
      _ ≤ 12*(3*(r : ℝ))^8*(3*(r : ℝ)^2) := by gcongr
      _ = _ := by ring
  have hRhs : 0 ≤ 486*(r : ℝ)^5 := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hRhs).mp hSq

/-- One genuine box estimate works at every source lattice center,
through ACTUAL left translation, uniformly in every truncation. -/
theorem translated_integerBox_vertical_perimeter_bound (a : Point 2) {r : ℕ}
    (hr : 1 ≤ r) (K : ℕ) :
    ‖cutVerticalVector (a • integerBox 2 r) K‖ ≤ 486*(r : ℝ)^5 := by
  rw [cutVerticalVector_left_smul]
  exact integerBox_vertical_perimeter_bound hr K

/-- The actual infinite weighted series is summable and obeys the same
R^10 squared bound. Summability is proved from every finite partial sum,
so the result does not rely on the default value of a nonsummable tsum. -/
theorem integerBox_vertical_series_bound {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun k : ℕ =>
      (rightBoundaryCard (integerBox 2 r) (central 2 ((k+1 : ℕ) : ℤ)) : ℝ)^2/((k+1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ, (rightBoundaryCard (integerBox 2 r) (central 2 ((k+1 : ℕ) : ℤ)) : ℝ)^2/
      ((k+1 : ℕ) : ℝ)^2) ≤ (486*(r : ℝ)^5)^2 := by
  let f (k : ℕ) : ℝ :=
    (rightBoundaryCard (integerBox 2 r) (central 2 ((k+1 : ℕ) : ℤ)) : ℝ)^2/((k+1 : ℕ) : ℝ)^2
  have hf (k : ℕ) : 0 ≤ f k := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hPartial (K : ℕ) : (∑ k ∈ Finset.range K, f k) ≤ (486*(r : ℝ)^5)^2 := by
    have hRange : (∑ k ∈ Finset.range K, f k)=‖cutVerticalVector (integerBox 2 r) K‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [cutVerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,div_pow]
      change (∑ k ∈ Finset.range K, f k)=∑ k : Fin K, f k.val
      exact Finset.sum_range f
    rw [hRange]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (integerBox_vertical_perimeter_bound hr K)
  exact ⟨summable_of_sum_range_le hf hPartial,Real.tsum_le_of_sum_range_le hf hPartial⟩

#print axioms integerBox_vertical_perimeter_bound
#print axioms translated_integerBox_vertical_perimeter_bound
#print axioms integerBox_vertical_series_bound

end
end RicciVerification.L1Perimeter
