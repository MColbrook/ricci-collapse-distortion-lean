module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact dyadic scales and a finite residue period for the constructive
Assouad series. The period makes both geometric tails uniformly small.
All inequalities use kernel-checked real-power/Archimedean lemmas. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section

/-- The actual scale at every positive or negative integer level. -/
def dyadicScale (j : ℤ) : ℝ := (1/2 : ℝ)^j

theorem dyadicScale_pos (j : ℤ) : 0 < dyadicScale j := zpow_pos (by norm_num) j

@[simp] theorem dyadicScale_nat (n : ℕ) : dyadicScale n = (1/2 : ℝ)^n := by
  simp only [dyadicScale,zpow_natCast]

@[simp] theorem dyadicScale_neg_nat (n : ℕ) : dyadicScale (-(n : ℤ)) = (2 : ℝ)^n := by
  simp only [dyadicScale,one_div,zpow_neg,zpow_natCast,inv_pow,inv_inv]

theorem dyadicScale_add (j k : ℤ) : dyadicScale (j+k) = dyadicScale j*dyadicScale k := by
  exact zpow_add₀ (by norm_num : (1/2 : ℝ) ≠ 0) j k

/-- Every positive distance is seen by a genuine dyadic scale in the feature band. -/
theorem exists_appropriate_dyadic_scale {d : ℝ} (hd : 0 < d) :
    ∃ j : ℤ, 4*dyadicScale j ≤ d ∧ d ≤ 8*dyadicScale j := by
  by_cases hd4 : d ≤ 4
  · obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one
      (by linarith : 0 < d/4) (by linarith : d/4 ≤ 1)
      (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨(n+1 : ℕ),?_,?_⟩
    · rw [dyadicScale_nat]
      linarith
    · rw [dyadicScale_nat,pow_succ]
      linarith
  · obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near
      (by linarith : 1 ≤ d/4) (by norm_num : 1 < (2 : ℝ))
    refine ⟨-(n : ℤ),?_,?_⟩
    · rw [dyadicScale_neg_nat]
      linarith
    · rw [dyadicScale_neg_nat]
      rw [pow_succ] at hhi
      linarith

/-- The scalar snowflake weight times its scale is exactly the alpha power. -/
theorem dyadicScale_mul_weight (α : ℝ) (j : ℤ) :
    dyadicScale j^(α-1)*dyadicScale j = dyadicScale j^α := by
  calc
    _ = dyadicScale j^(α-1)*dyadicScale j^(1 : ℝ) := by rw [Real.rpow_one]
    _ = dyadicScale j^((α-1)+1) := (Real.rpow_add (dyadicScale_pos j) _ _).symm
    _ = _ := by congr 1; ring

/-- A single finite period simultaneously makes fine and coarse scale tails small. -/
theorem exists_period_with_small_tails {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ L : ℕ, 1 ≤ L ∧
      (1/2 : ℝ)^((L : ℝ)*α) ≤ 1/100 ∧
      (1/2 : ℝ)^((L : ℝ)*(1-α)) ≤ 1/100 := by
  let q : ℝ := (1/2 : ℝ)^α
  let t : ℝ := (1/2 : ℝ)^(1-α)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have ht1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1/100)
    (max_lt hq1 ht1)
  have hL0 : L ≠ 0 := by
    intro h
    subst L
    norm_num at hL
  have hqL : q^L ≤ 1/100 :=
    (pow_le_pow_left₀ hq0 (le_max_left q t) L).trans hL.le
  have htL : t^L ≤ 1/100 :=
    (pow_le_pow_left₀ ht0 (le_max_right q t) L).trans hL.le
  refine ⟨L,Nat.one_le_iff_ne_zero.mpr hL0,?_,?_⟩
  · calc
      (1/2 : ℝ)^((L : ℝ)*α) = (1/2 : ℝ)^(α*(L : ℝ)) := by congr 1; ring
      _ = q^L := Real.rpow_mul_natCast (by norm_num) α L
      _ ≤ _ := hqL
  · calc
      (1/2 : ℝ)^((L : ℝ)*(1-α)) = (1/2 : ℝ)^((1-α)*(L : ℝ)) := by congr 1; ring
      _ = t^L := Real.rpow_mul_natCast (by norm_num) (1-α) L
      _ ≤ _ := htL

end
end RicciVerification.Snowflake
