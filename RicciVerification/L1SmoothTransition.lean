module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A genuine nonnegative smooth unit-mass transition kernel, reused from
Mathlib's Real.smoothTransition (S. Gouëzel and Y. Kudryashov, Apache-2.0).
These exact mass/support estimates will regularize the actual graph cuts
in the constructive L1 endpoint, with explicit vanishing error. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter
open scoped Topology
namespace RicciVerification.L1Endpoint
noncomputable section

def transitionKernel (x : ℝ) : ℝ := deriv Real.smoothTransition x

lemma transitionKernel_continuous : Continuous transitionKernel :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)

lemma transitionKernel_nonneg (x : ℝ) : 0 ≤ transitionKernel x :=
  Real.smoothTransition.monotone.deriv_nonneg

lemma transitionKernel_zero_of_not_mem {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    transitionKernel x = 0 := by
  have hh : x < 0 ∨ 1 < x := by simpa only [mem_Icc,not_and_or,not_le] using hx
  rcases hh with hh | hh
  · have hd : HasDerivAt Real.smoothTransition 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [gt_mem_nhds hh] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le)
    exact hd.deriv
  · have hd : HasDerivAt Real.smoothTransition 0 x :=
      (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hh] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le)
    exact hd.deriv

lemma transitionKernel_hasCompactSupport : HasCompactSupport transitionKernel := by
  have hs : Function.support transitionKernel ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra hh
    exact hx (transitionKernel_zero_of_not_mem hh)
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs isClosed_Icc)

lemma transitionKernel_integrable : Integrable transitionKernel :=
  transitionKernel_continuous.integrable_of_hasCompactSupport transitionKernel_hasCompactSupport

/-- The actual smooth nonnegative kernel has mass exactly one. -/
theorem transitionKernel_integral : (∫ x : ℝ, transitionKernel x) = 1 := by
  classical
  have he : transitionKernel = (Icc (0 : ℝ) 1).indicator transitionKernel := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,transitionKernel_zero_of_not_mem hx]
  calc
    _ = ∫ x in Icc (0 : ℝ) 1, transitionKernel x := by
      conv_lhs => rw [he]
      rw [integral_indicator measurableSet_Icc]
    _ = ∫ x in Ioc (0 : ℝ) 1, transitionKernel x := integral_Icc_eq_integral_Ioc
    _ = ∫ x in (0 : ℝ)..1, transitionKernel x :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    _ = Real.smoothTransition 1-Real.smoothTransition 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => ((Real.smoothTransition.contDiff (n := 1)).differentiable
          (by norm_num) x).hasDerivAt)
        (transitionKernel_continuous.intervalIntegrable 0 1)
    _ = 1 := by simp

lemma transitionKernel_firstMoment_bound (x : ℝ) :
    ‖|x| *transitionKernel x‖ ≤ transitionKernel x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg x)
      (transitionKernel_nonneg x)),abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (transitionKernel_nonneg x) hx.2
  · rw [transitionKernel_zero_of_not_mem hx]
    simp

lemma transitionKernel_firstMoment_integrable :
    Integrable (fun x : ℝ => |x| *transitionKernel x) :=
  transitionKernel_integrable.mono'
    (continuous_abs.mul transitionKernel_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall transitionKernel_firstMoment_bound)

/-- First absolute moment at most one, from actual compact support and
unit mass rather than a numerical oracle. -/
theorem transitionKernel_firstMoment :
    (∫ x : ℝ, |x| *transitionKernel x) ≤ 1 := by
  rw [← transitionKernel_integral]
  apply integral_mono transitionKernel_firstMoment_integrable transitionKernel_integrable
  intro x
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ transitionKernel_firstMoment_bound x)

#print axioms transitionKernel_hasCompactSupport
#print axioms transitionKernel_integral
#print axioms transitionKernel_firstMoment

end
end RicciVerification.L1Endpoint
