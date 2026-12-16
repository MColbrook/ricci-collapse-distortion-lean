module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute two-sided geometric control for the constructive Assouad map.
This proves convergence and explicit error bounds for the actual scalar
series; it does not treat an infinite sum as a formal finite expression. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section

/-- The exact sum of a constant multiple of the positive geometric tail. -/
theorem hasSum_geometric_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (A : ℝ) :
    HasSum (fun n : ℕ => A*q^(n+1)) (A*q/(1-q)) := by
  convert (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A*q) using 1
  · funext n
    rw [pow_succ]
    ring
  · rw [div_eq_mul_inv]

/-- Genuine convergence and error bounds on both sides of the distinguished
term of a real integer-indexed series. -/
theorem two_sided_geometric_control (f : ℤ → ℝ) {q t A B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hplus : ∀ n : ℕ, |f ((n : ℤ)+1)| ≤ A*q^(n+1))
    (hminus : ∀ n : ℕ, |f (-((n : ℤ)+1))| ≤ B*t^(n+1)) :
    Summable f ∧
      f 0-A*q/(1-q)-B*t/(1-t) ≤ ∑' j : ℤ, f j ∧
      |∑' j : ℤ, f j| ≤ |f 0|+A*q/(1-q)+B*t/(1-t) := by
  have hGq := hasSum_geometric_tail hq0 hq1 A
  have hGt := hasSum_geometric_tail ht0 ht1 B
  have hsp : Summable (fun n : ℕ => f ((n : ℤ)+1)) :=
    hGq.summable.of_norm_bounded (by intro n; simpa only [Real.norm_eq_abs] using hplus n)
  have hsm : Summable (fun n : ℕ => f (-((n : ℤ)+1))) :=
    hGt.summable.of_norm_bounded (by intro n; simpa only [Real.norm_eq_abs] using hminus n)
  have hs : Summable f := hsp.of_add_one_of_neg_add_one hsm
  have hp : |∑' n : ℕ, f ((n : ℤ)+1)| ≤ A*q/(1-q) := by
    simpa only [Real.norm_eq_abs] using hsp.hasSum.norm_le_of_bounded hGq
      (by intro n; simpa only [Real.norm_eq_abs] using hplus n)
  have hm : |∑' n : ℕ, f (-((n : ℤ)+1))| ≤ B*t/(1-t) := by
    simpa only [Real.norm_eq_abs] using hsm.hasSum.norm_le_of_bounded hGt
      (by intro n; simpa only [Real.norm_eq_abs] using hminus n)
  have hdecomp := tsum_of_add_one_of_neg_add_one hsp hsm
  refine ⟨hs,?_,?_⟩
  · rw [hdecomp]
    linarith [neg_abs_le (∑' n : ℕ, f ((n : ℤ)+1)),
      neg_abs_le (∑' n : ℕ, f (-((n : ℤ)+1)))]
  · rw [hdecomp]
    have h1 := abs_add_le (∑' n : ℕ, f ((n : ℤ)+1)) (f 0)
    have h2 := abs_add_le ((∑' n : ℕ, f ((n : ℤ)+1))+f 0)
      (∑' n : ℕ, f (-((n : ℤ)+1)))
    linarith

end
end RicciVerification.Snowflake
