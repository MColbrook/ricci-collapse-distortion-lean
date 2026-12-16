module

public import RicciVerification.L1GridHeight
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp

/-! Uniform actual source-graph height from the proved finite-grid
separation and a kernel-checked finite geometric sum. No infinite-limit
or graph-energy conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma inverse_scale_sum_bound (α ρ : ℕ) (hα : 0 < α) (hρ : 2 ≤ ρ) (i : ℕ) :
    (∑ j ∈ Finset.range i, 1/((α : ℝ)^2*(ρ : ℝ)^j)) ≤ 2/(α : ℝ)^2 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hr : (0 : ℝ) < ρ := by linarith
  have hrhalf : (1 : ℝ)/(ρ : ℝ) ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith)
  have he (j : ℕ) : 1/((α : ℝ)^2*(ρ : ℝ)^j) =
      (1/(α : ℝ)^2)*((1 : ℝ)/(ρ : ℝ))^j := by
    rw [one_div_pow]
    field_simp [ha.ne',hr.ne']
  have hg := geom_sum_mul_neg (1/2 : ℝ) i
  have hs : (∑ j ∈ Finset.range i, (1/2 : ℝ)^j) ≤ 2 := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) i]
  calc
    _ = (1/(α : ℝ)^2)*∑ j ∈ Finset.range i, ((1 : ℝ)/(ρ : ℝ))^j := by
      simp_rw [he]
      rw [Finset.mul_sum]
    _ ≤ (1/(α : ℝ)^2)*∑ j ∈ Finset.range i, (1/2 : ℝ)^j := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (by positivity) hrhalf j)
    _ ≤ (1/(α : ℝ)^2)*2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2/(α : ℝ)^2 := by ring

/-- Genuine uniform height of every finite constructed source graph.
The constant2 is absolute; no restriction i<=α⁴ is needed for height. -/
theorem sourceGraph_height (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (i : ℕ) (q : ℝ × ℝ) :
    |sourceGraph α ρ hα hρ i q| ≤ 2/(α : ℝ)^2 :=
  (sourceGraph_height_sum α ρ hα hρ i q).trans (inverse_scale_sum_bound α ρ hα hρ2 i)

#print axioms inverse_scale_sum_bound
#print axioms sourceGraph_height

end
end RicciVerification.L1Endpoint
