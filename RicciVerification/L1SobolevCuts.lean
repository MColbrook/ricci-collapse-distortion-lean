module

public import RicciVerification.L1GlobalIsoperimetry
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine finite L^(6/5) Sobolev cut estimates from the proved actual
H5 global isoperimetric inequality. The target is the canonical finite
PiLp norm. All rational powers and numerical bounds are kernel checked;
there is no assumed Sobolev or relative-isoperimetric theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset WithLp
open scoped ENNReal BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev sobolevExponent : ℝ≥0∞ := (6 : ℝ≥0∞)/5
local instance : Fact (1 ≤ sobolevExponent) := ⟨by
  change (1 : ℝ≥0∞) ≤ 6/5
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by simp)]
  norm_num⟩

@[simp] lemma sobolevExponent_toReal : sobolevExponent.toReal=(6/5 : ℝ) := by
  norm_num [sobolevExponent]

def finiteSobolevVector (T : Finset (Point 2)) (f : Point 2 → ℝ) :
    PiLp sobolevExponent (fun _ : T => ℝ) := toLp sobolevExponent (fun x => f x.val)

/-- The actual canonical L^(6/5) cut norm obeys the correct sixth-power
cardinality bound on every finite sample, even when it omits cut points. -/
theorem finite_sobolev_cut_norm_power (A T : Finset (Point 2)) :
    ‖finiteSobolevVector T (cutIndicator A)‖^6 ≤ (A.card : ℝ)^5 := by
  let B : Finset T := Finset.univ.filter (fun x => x.val ∈ A)
  have hCard : B.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy he
      exact Subtype.ext he
  have hSum : (∑ x : T, ‖cutIndicator A x.val‖^(6/5 : ℝ))=(B.card : ℝ) := by
    calc
      _ = ∑ x : T, if x.val ∈ A then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hxA : x.val ∈ A <;> norm_num [cutIndicator,hxA]
      _ = _ := by simp [B]
  have hNorm : ‖finiteSobolevVector T (cutIndicator A)‖=(B.card : ℝ)^(5/6 : ℝ) := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    change (∑ x : T, ‖cutIndicator A x.val‖^sobolevExponent.toReal)^(1/sobolevExponent.toReal)=_
    rw [sobolevExponent_toReal,hSum]
    norm_num
  have hPower : ((B.card : ℝ)^(5/6 : ℝ))^6=(B.card : ℝ)^5 := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _) (5/6 : ℝ) 6]
    norm_num
  rw [hNorm,hPower]
  exact_mod_cast Nat.pow_le_pow_left hCard 5

/-- Genuine finite-sample cut Sobolev estimate for every finite H5 cut,
with an explicit absolute constant. The right side is the ACTUAL source
horizontal boundary, not a surrogate norm or a regularity assumption. -/
theorem finite_sobolev_cut_bound (A T : Finset (Point 2)) :
    ‖finiteSobolevVector T (cutIndicator A)‖ ≤ 256*(horizontalBoundaryCard A : ℝ) := by
  have hPow := finite_sobolev_cut_norm_power A T
  have hIso : (A.card : ℝ)^5 ≤ 17592186044416*(horizontalBoundaryCard A : ℝ)^6 := by
    exact_mod_cast source_hfive_global_isoperimetry A
  have hSix : ‖finiteSobolevVector T (cutIndicator A)‖^6 ≤
      (256*(horizontalBoundaryCard A : ℝ))^6 := by
    calc
      _ ≤ (A.card : ℝ)^5 := hPow
      _ ≤ 17592186044416*(horizontalBoundaryCard A : ℝ)^6 := hIso
      _ ≤ (256 : ℝ)^6*(horizontalBoundaryCard A : ℝ)^6 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide)).mp hSix

#print axioms finite_sobolev_cut_norm_power
#print axioms finite_sobolev_cut_bound

end
end RicciVerification.L1Perimeter
