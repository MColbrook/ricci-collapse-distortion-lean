module

public import RicciVerification.L1FiberRegularization
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-! Actual affine transition-kernel mass and vanishing first moment.
These are canonical real Haar changes of variables and the proved
compact support of the concrete kernel. No distribution or perimeter
formula is used. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set
namespace RicciVerification.L1Endpoint
noncomputable section

lemma scaledTransitionKernel_nonneg {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    0 ≤ scaledTransitionKernel ε a b :=
  div_nonneg (transitionKernel_nonneg _) hε.le

lemma scaledTransitionKernel_continuous (ε a : ℝ) : Continuous (scaledTransitionKernel ε a) := by
  exact (transitionKernel_continuous.comp
    ((continuous_id.sub continuous_const).div_const ε)).div_const ε

lemma scaledTransitionKernel_zero_off {ε : ℝ} (hε : 0 < ε) (a : ℝ) {b : ℝ}
    (hb : b ∉ Icc a (a+ε)) : scaledTransitionKernel ε a b = 0 := by
  have hh : (b-a)/ε ∉ Icc (0 : ℝ) 1 := by
    intro h
    apply hb
    exact ⟨by have := (le_div_iff₀ hε).1 h.1;linarith,
      by have := (div_le_iff₀ hε).1 h.2;linarith⟩
  unfold scaledTransitionKernel
  rw [transitionKernel_zero_of_not_mem hh,zero_div]

lemma scaledTransitionKernel_integrable {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (scaledTransitionKernel ε a) := by
  exact ((transitionKernel_integrable.comp_div hε.ne').comp_sub_right a).div_const ε

/-- Actual unit mass after arbitrary real translation and positive scaling. -/
theorem scaledTransitionKernel_integral {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (∫ b : ℝ, scaledTransitionKernel ε a b) = 1 := by
  unfold scaledTransitionKernel
  rw [integral_div]
  rw [integral_sub_right_eq_self (fun b : ℝ => transitionKernel (b/ε)) a]
  rw [Measure.integral_comp_div,transitionKernel_integral,smul_eq_mul,abs_of_pos hε]
  simpa only [mul_one] using div_self hε.ne'

lemma scaledTransitionKernel_moment_bound {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ‖|b-a| * scaledTransitionKernel ε a b‖ ≤ ε*scaledTransitionKernel ε a b := by
  by_cases hb : b ∈ Icc a (a+ε)
  · rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (abs_nonneg _) (scaledTransitionKernel_nonneg hε a b))]
    exact mul_le_mul_of_nonneg_right
      ((abs_le).2 ⟨by linarith [hb.1],by linarith [hb.2]⟩)
      (scaledTransitionKernel_nonneg hε a b)
  · rw [scaledTransitionKernel_zero_off hε a hb]
    simp

lemma scaledTransitionKernel_moment_integrable {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun b : ℝ => |b-a| * scaledTransitionKernel ε a b) :=
  ((scaledTransitionKernel_integrable hε a).const_mul ε).mono'
    ((continuous_id.sub continuous_const).abs.mul
      (scaledTransitionKernel_continuous ε a)).aestronglyMeasurable
    (Filter.Eventually.of_forall (scaledTransitionKernel_moment_bound hε a))

/-- The actual first absolute moment tends to zero with the scale. -/
theorem scaledTransitionKernel_moment {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (∫ b : ℝ, |b-a| * scaledTransitionKernel ε a b) ≤ ε := by
  calc
    _ ≤ ∫ b : ℝ, ε*scaledTransitionKernel ε a b := by
      apply integral_mono (scaledTransitionKernel_moment_integrable hε a)
        ((scaledTransitionKernel_integrable hε a).const_mul ε)
      intro b
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm ▸ scaledTransitionKernel_moment_bound hε a b)
    _ = ε := by rw [integral_const_mul,scaledTransitionKernel_integral hε a,mul_one]

#print axioms scaledTransitionKernel_integral
#print axioms scaledTransitionKernel_moment_integrable
#print axioms scaledTransitionKernel_moment

end
end RicciVerification.L1Endpoint
