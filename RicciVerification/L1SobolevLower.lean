module

public import RicciVerification.L1Sobolev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Genuine finite canonical Sobolev norm lower bounds. A scalar cut
minus ANY real constant has L^(6/5) mass on at least its smaller side.
No bound or special assumption on the subtracting constant is required.
All rational-power identities and numerical constants are kernel checked. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset WithLp
open scoped ENNReal BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice
local instance : Fact (1 ≤ sobolevExponent) := ⟨by
  change (1 : ℝ≥0∞) ≤ 6/5
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by simp)]
  norm_num⟩

/-- Exact canonical finite L^(6/5) norm identity, expressed using ordinary
fifth and sixth powers of nonnegative real sums. -/
theorem finite_sobolev_norm_power (T : Finset (Point 2)) (f : Point 2 → ℝ) :
    ‖finiteSobolevVector T f‖^6=(∑ x ∈ T, |f x|^(6/5 : ℝ))^5 := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  change ((∑ x : T, |f x.val|^sobolevExponent.toReal)^(1/sobolevExponent.toReal))^6=_
  rw [sobolevExponent_toReal,Finset.sum_coe_sort T (fun x : Point 2 => |f x|^(6/5 : ℝ))]
  have hRat : (1/(6/5 : ℝ))=(5/6 : ℝ) := by norm_num
  rw [hRat,←Real.rpow_mul_natCast (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) (5/6 : ℝ) 6]
  norm_num

/-- Genuine lower bound from actual values on any subset of the finite
sample, with the exact canonical norm and no cardinality assumption. -/
theorem finite_sobolev_subset_lower (T S : Finset (Point 2)) (f : Point 2 → ℝ)
    (hST : S ⊆ T) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x ∈ S, c ≤ |f x|) :
    (S.card : ℝ)^5*c^6 ≤ ‖finiteSobolevVector T f‖^6 := by
  have hSum : (S.card : ℝ)*c^(6/5 : ℝ) ≤ ∑ x ∈ T, |f x|^(6/5 : ℝ) := by
    calc
      _ = ∑ _x ∈ S, c^(6/5 : ℝ) := by simp
      _ ≤ ∑ x ∈ S, |f x|^(6/5 : ℝ) := Finset.sum_le_sum fun x hx =>
        Real.rpow_le_rpow hc (hf x hx) (by norm_num)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hPower : (c^(6/5 : ℝ))^5=c^6 := by
    rw [←Real.rpow_mul_natCast hc (6/5 : ℝ) 5]
    norm_num
  rw [finite_sobolev_norm_power]
  calc
    (S.card : ℝ)^5*c^6=((S.card : ℝ)*c^(6/5 : ℝ))^5 := by rw [mul_pow,hPower]
    _ ≤ _ := by gcongr

/-- A genuine cut minus any real constant retains Sobolev mass on its
smaller side. This applies to the actual mean-subtracted cutoff without
assuming that its mean lies in a prescribed range. -/
theorem finite_cut_oscillation_sobolev_lower (A T : Finset (Point 2)) (f : Point 2 → ℝ)
    (mu : ℝ) (hf : ∀ x ∈ T, f x=cutIndicator A x-mu) :
    (((min (insideCard T A) (outsideCard T A) : ℕ) : ℝ))^5 ≤
      64*‖finiteSobolevVector T f‖^6 := by
  by_cases hmu : mu ≤ (1/2 : ℝ)
  · let S := T.filter (fun x => x ∈ A)
    have hVal (x : Point 2) (hx : x ∈ S) : (1/2 : ℝ) ≤ |f x| := by
      obtain ⟨hxT,hxA⟩ := Finset.mem_filter.mp hx
      rw [hf x hxT]
      simp only [cutIndicator,ite_eq_left hxA]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hLower := finite_sobolev_subset_lower T S f (Finset.filter_subset _ _) (by norm_num) hVal
    have hMinPow : (((min (insideCard T A) (outsideCard T A) : ℕ) : ℝ))^5 ≤ (S.card : ℝ)^5 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.min_le_left (insideCard T A) (outsideCard T A)) 5
    norm_num at hLower
    nlinarith
  · have hmu' : (1/2 : ℝ) ≤ mu := (lt_of_not_ge hmu).le
    let S := T.filter (fun x => x ∉ A)
    have hVal (x : Point 2) (hx : x ∈ S) : (1/2 : ℝ) ≤ |f x| := by
      obtain ⟨hxT,hxA⟩ := Finset.mem_filter.mp hx
      rw [hf x hxT]
      simp only [cutIndicator,ite_eq_right hxA,zero_sub,abs_neg]
      rw [abs_of_nonneg (by linarith)]
      exact hmu'
    have hLower := finite_sobolev_subset_lower T S f (Finset.filter_subset _ _) (by norm_num) hVal
    have hMinPow : (((min (insideCard T A) (outsideCard T A) : ℕ) : ℝ))^5 ≤ (S.card : ℝ)^5 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.min_le_right (insideCard T A) (outsideCard T A)) 5
    norm_num at hLower
    nlinarith

#print axioms finite_sobolev_norm_power
#print axioms finite_sobolev_subset_lower
#print axioms finite_cut_oscillation_sobolev_lower

end
end RicciVerification.L1Perimeter
