module

public import RicciVerification.L1SourceIncrementVertical

/-! True telescoping of the actual graph's intrinsic derivative, and
its genuine vertical derivative. Finite geometric growth controls the
sum of actual preceding increment derivatives; no independent energy
or adapted coefficient sequence is introduced. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceStageIncrement_contDiff_one (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) :
    ContDiff ℝ 1 (sourceStageIncrement α ρ hα hρ i) := by
  have he : sourceStageIncrement α ρ hα hρ i =
      graphIntrinsicDerivative (sourceGraph α ρ hα hρ (i+1)) (sourceGraph α ρ hα hρ (i+1))-
        graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) := by
    funext q
    exact sourceStageIncrement_eq α ρ hα hρ i q
  rw [he]
  exact (graphIntrinsicDerivative_contDiff_one _ _
    ((sourceGraph α ρ hα hρ (i+1)).smooth.of_le (by simp))
    ((sourceGraph α ρ hα hρ (i+1)).smooth.of_le (by simp))).sub
    (graphIntrinsicDerivative_contDiff_one _ _
      ((sourceGraph α ρ hα hρ i).smooth.of_le (by simp))
      ((sourceGraph α ρ hα hρ i).smooth.of_le (by simp)))

/-- The actual intrinsic derivative is the true finite sum of its
nonlinear stage increments. -/
theorem sourceGraph_intrinsicDerivative_sum (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ)
    (i : ℕ) (q : ℝ × ℝ) :
    graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) q =
      ∑ j ∈ Finset.range i, sourceStageIncrement α ρ hα hρ j q := by
  induction i with
  | zero =>
    change (fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) q) _ = _
    rw [fderiv_const_apply]
    simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have he := sourceStageIncrement_eq α ρ hα hρ i q
    linarith

lemma sourceGraph_verticalIntrinsicDerivative_sum (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ)
    (i : ℕ) (q : ℝ × ℝ) :
    graphVerticalDerivative (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (sourceGraph α ρ hα hρ i)) q =
      ∑ j ∈ Finset.range i, graphVerticalDerivative (sourceStageIncrement α ρ hα hρ j) q := by
  have he : graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) =
      fun w => ∑ j ∈ Finset.range i, sourceStageIncrement α ρ hα hρ j w := by
    funext w
    exact sourceGraph_intrinsicDerivative_sum α ρ hα hρ i w
  rw [he]
  unfold graphVerticalDerivative
  rw [fderiv_fun_sum (fun j _ => (sourceStageIncrement_contDiff_one α ρ hα hρ j).differentiable (by norm_num) q)]
  simp

lemma square_growth_sum_bound (ρ : ℕ) (hρ2 : 2 ≤ ρ) (i : ℕ) :
    (∑ j ∈ Finset.range i, (ρ : ℝ)^(2*j)) ≤ 2*(ρ : ℝ)^(2*i)/(ρ : ℝ)^2 := by
  have hr2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
  have hr : (0 : ℝ) < ρ := by linarith
  have hc : 2/(ρ : ℝ)^2+1 ≤ 2 := by
    have hh : (2 : ℝ) ≤ (ρ : ℝ)^2 := by nlinarith
    have hd : 2/(ρ : ℝ)^2 ≤ 1 := (div_le_one (pow_pos hr 2)).2 hh
    linarith
  induction i with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,mul_zero,pow_zero];positivity
  | succ i ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2*(ρ : ℝ)^(2*i)/(ρ : ℝ)^2+(ρ : ℝ)^(2*i) := add_le_add ih le_rfl
      _ = (ρ : ℝ)^(2*i)*(2/(ρ : ℝ)^2+1) := by ring
      _ ≤ (ρ : ℝ)^(2*i)*2 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by
        rw [show 2*(i+1) = 2*i+2 by omega,pow_add]
        field_simp [hr.ne'] <;> ring

/-- Genuine vertical partial of the actual source intrinsic derivative,
with the previous-stage rho^-2 gain retained. -/
theorem sourceGraph_verticalIntrinsicDerivative_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (sourceGraph α ρ hα hρ i)) q| ≤
      2*(10*C+28*C^2)*(ρ : ℝ)^(2*i)/(ρ : ℝ)^2 := by
  rw [sourceGraph_verticalIntrinsicDerivative_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range i, |graphVerticalDerivative (sourceStageIncrement α ρ hα hρ j) q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range i, (10*C+28*C^2)*(ρ : ℝ)^(2*j) :=
      Finset.sum_le_sum (fun j _ => sourceStageIncrement_vertical_bound C hC hβx hβz hβzz hβxz
        α ρ hα hρ hρ2 hscale hρ3 j q)
    _ = (10*C+28*C^2)*(∑ j ∈ Finset.range i, (ρ : ℝ)^(2*j)) := by rw [Finset.mul_sum]
    _ ≤ (10*C+28*C^2)*(2*(ρ : ℝ)^(2*i)/(ρ : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (square_growth_sum_bound ρ hρ2 i) (by positivity)
    _ = _ := by ring

#print axioms sourceGraph_intrinsicDerivative_sum
#print axioms sourceGraph_verticalIntrinsicDerivative_sum
#print axioms square_growth_sum_bound
#print axioms sourceGraph_verticalIntrinsicDerivative_bound

end
end RicciVerification.L1Endpoint
