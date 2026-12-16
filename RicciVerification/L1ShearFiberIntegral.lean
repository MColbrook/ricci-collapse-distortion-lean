module

public import RicciVerification.L1SmoothedDerivative

/-! True b-integral of the actual smoothed X derivative. The actual
kernel's proved unit mass and vanishing first moment give the source
intrinsic term plus its explicit epsilon vertical error. This is one
fibre integral; no perimeter formula or horizontal cut bound is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory
namespace RicciVerification.L1Endpoint
noncomputable section

lemma scaledKernel_shear_domination {ε : ℝ} (hε : 0 < ε) (a I Z b : ℝ) :
    ‖-scaledTransitionKernel ε a b*(I+(a-b)*Z)‖ ≤
      scaledTransitionKernel ε a b*|I|+(|b-a| * scaledTransitionKernel ε a b)*|Z| := by
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (scaledTransitionKernel_nonneg hε a b)]
  calc
    _ ≤ scaledTransitionKernel ε a b*(|I|+|(a-b)*Z|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (scaledTransitionKernel_nonneg hε a b)
    _ = _ := by rw [abs_mul,abs_sub_comm a b];ring

/-- Genuine unit-mass/first-moment estimate for the actual smoothed
shear derivative, with actual integrability discharged. -/
theorem scaledKernel_shear_integral {ε : ℝ} (hε : 0 < ε) (a I Z : ℝ) :
    Integrable (fun b : ℝ => -scaledTransitionKernel ε a b*(I+(a-b)*Z)) ∧
      (∫ b : ℝ, ‖-scaledTransitionKernel ε a b*(I+(a-b)*Z)‖) ≤ |I|+ε*|Z| := by
  let G : ℝ → ℝ := fun b => -scaledTransitionKernel ε a b*(I+(a-b)*Z)
  let H : ℝ → ℝ := fun b => scaledTransitionKernel ε a b*|I|+
    (|b-a| * scaledTransitionKernel ε a b)*|Z|
  have h1 := (scaledTransitionKernel_integrable hε a).mul_const |I|
  have h2 := (scaledTransitionKernel_moment_integrable hε a).mul_const |Z|
  have hH : Integrable H := h1.add h2
  have hGcont : Continuous G := by
    exact (scaledTransitionKernel_continuous ε a).neg.mul
      (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
  have hG : Integrable G := hH.mono' hGcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (scaledKernel_shear_domination hε a I Z))
  refine ⟨hG,?_⟩
  calc
    _ ≤ ∫ b : ℝ, H b := integral_mono hG.norm hH (scaledKernel_shear_domination hε a I Z)
    _ = |I|+(∫ b : ℝ, |b-a| * scaledTransitionKernel ε a b)*|Z| := by
      change (∫ b : ℝ, scaledTransitionKernel ε a b*|I|+(|b-a| * scaledTransitionKernel ε a b)*|Z|) = _
      rw [integral_add h1 h2,integral_mul_const,integral_mul_const,scaledTransitionKernel_integral hε a,one_mul]
    _ ≤ |I|+ε*|Z| := add_le_add le_rfl (mul_le_mul_of_nonneg_right (scaledTransitionKernel_moment hε a) (abs_nonneg Z))

/-- The actual b-integrated negative-shear derivative for an arbitrary
actual graph function, specialized to its true intrinsic/vertical jets. -/
theorem smoothedFiber_shear_derivative_integral (ψ : ℝ × ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ × ℝ) :
    (∫ b : ℝ, ‖-scaledTransitionKernel ε (ψ w) b*
      (graphIntrinsicDerivative ψ ψ w+(ψ w-b)*graphVerticalDerivative ψ w)‖) ≤
        |graphIntrinsicDerivative ψ ψ w|+ε*|graphVerticalDerivative ψ w| :=
  (scaledKernel_shear_integral hε (ψ w) (graphIntrinsicDerivative ψ ψ w) (graphVerticalDerivative ψ w)).2

#print axioms scaledKernel_shear_integral
#print axioms smoothedFiber_shear_derivative_integral

end
end RicciVerification.L1Endpoint
