module

public import RicciVerification.L1SourceHeight

/-! Actual uniform tail height of the constructed source graphs. True
finite-grid insertion heights telescope and a proved finite geometric
sum bounds every later-stage difference, with no limit or convergence
assumption and with constants independent of both stage indices. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open scoped BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceGraph_height_difference_sum (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ)
    (m k : ℕ) (q : ℝ × ℝ) :
    |sourceGraph α ρ hα hρ (m+k) q-sourceGraph α ρ hα hρ m q| ≤
      ∑ j ∈ Finset.range k, 1/((α : ℝ)^2*(ρ : ℝ)^(m+j)) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,sourceGraph_succ,Finset.sum_range_succ]
    have he : sourceGraph α ρ hα hρ (m+k) q+
        gridBumpSum (sourceGraph α ρ hα hρ (m+k)) (ρ^(m+k)) (α^2*ρ^(2*(m+k)))
          (1/((α : ℝ)^2*(ρ : ℝ)^(m+k))) q-sourceGraph α ρ hα hρ m q =
        (sourceGraph α ρ hα hρ (m+k) q-sourceGraph α ρ hα hρ m q)+
          gridBumpSum (sourceGraph α ρ hα hρ (m+k)) (ρ^(m+k)) (α^2*ρ^(2*(m+k)))
            (1/((α : ℝ)^2*(ρ : ℝ)^(m+k))) q := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add ih (gridBumpSum_height _ (pow_pos hρ _)
      (mul_pos (pow_pos hα 2) (pow_pos hρ _)) (by positivity) q))

lemma inverse_scale_tail_sum_bound (α ρ : ℕ) (hα : 0 < α) (hρ : 2 ≤ ρ) (m k : ℕ) :
    (∑ j ∈ Finset.range k, 1/((α : ℝ)^2*(ρ : ℝ)^(m+j))) ≤
      2/((α : ℝ)^2*(ρ : ℝ)^m) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have he (j : ℕ) : 1/((α : ℝ)^2*(ρ : ℝ)^(m+j)) =
      (1/(ρ : ℝ)^m)*(1/((α : ℝ)^2*(ρ : ℝ)^j)) := by
    rw [pow_add]
    field_simp [ha.ne',hr.ne']
  calc
    _ = (1/(ρ : ℝ)^m)*(∑ j ∈ Finset.range k, 1/((α : ℝ)^2*(ρ : ℝ)^j)) := by
      simp_rw [he]
      rw [Finset.mul_sum]
    _ ≤ (1/(ρ : ℝ)^m)*(2/(α : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (inverse_scale_sum_bound α ρ hα hρ k) (by positivity)
    _ = _ := by field_simp [ha.ne',hr.ne']

/-- Actual source tail height, simultaneously for every pair of ordered
finite stages. This controls the true change of intrinsic fields. -/
theorem sourceGraph_height_difference (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    {m n : ℕ} (hmn : m ≤ n) (q : ℝ × ℝ) :
    |sourceGraph α ρ hα hρ n q-sourceGraph α ρ hα hρ m q| ≤
      2/((α : ℝ)^2*(ρ : ℝ)^m) := by
  have hn : m+(n-m) = n := by omega
  have hh := (sourceGraph_height_difference_sum α ρ hα hρ m (n-m) q).trans
    (inverse_scale_tail_sum_bound α ρ hα hρ2 m (n-m))
  simpa only [hn] using hh

#print axioms sourceGraph_height_difference_sum
#print axioms inverse_scale_tail_sum_bound
#print axioms sourceGraph_height_difference

end
end RicciVerification.L1Endpoint
