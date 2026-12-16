module

public import RicciVerification.L1JacobianFormula
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Actual second vertical characteristic derivative. The first
Jacobian is the derivative of the genuine Picard flow, and its own
vertical derivative is obtained by the canonical compact-interval
parameter differentiation theorem and the proved exponential formula.
No independent Jacobian or jet function is postulated. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Filter
open scoped NNReal ContDiff Topology
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graphVerticalDerivative_contDiff_one (ψ : ℝ × ℝ → ℝ)
    (hSmooth : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (graphVerticalDerivative ψ) := by
  change ContDiff ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ ψ q ((0 : ℝ),1))
  exact (hSmooth.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)

lemma verticalFlow_comp_hasDerivAt (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (f : ℝ × ℝ → ℝ)
    (x t z : ℝ) (hf : DifferentiableAt ℝ f (x+t,verticalFlow ψ hψ x t z)) :
    HasDerivAt (fun u => f (x+t,verticalFlow ψ hψ x t u))
      (graphVerticalDerivative f (x+t,verticalFlow ψ hψ x t z)*
        verticalJacobian ψ hψ x t z) z := by
  have hi := (hasDerivAt_const z (x+t)).prodMk (verticalFlow_hasDerivAt ψ hψ hSmooth x t z)
  have hd := hf.hasFDerivAt.comp_hasDerivAt z hi
  have hv : ((0 : ℝ),verticalJacobian ψ hψ x t z) =
      verticalJacobian ψ hψ x t z • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext
    · change 0 = verticalJacobian ψ hψ x t z*0
      ring
    · change verticalJacobian ψ hψ x t z = verticalJacobian ψ hψ x t z*1
      ring
  have hc : fderiv ℝ f (x+t,verticalFlow ψ hψ x t z)
      ((0 : ℝ),verticalJacobian ψ hψ x t z) =
      graphVerticalDerivative f (x+t,verticalFlow ψ hψ x t z)*verticalJacobian ψ hψ x t z := by
    rw [hv,map_smul,smul_eq_mul]
    unfold graphVerticalDerivative
    ring
  exact hd.congr_deriv hc

/-- Exact derivative of the integrated actual coefficient with respect
to the initial central coordinate, for either sign of final time. -/
theorem integratedVerticalDerivative_hasDerivAt (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 2 ψ) (x t z : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..t,
      graphVerticalDerivative ψ (x+s,verticalFlow ψ hψ x s u))
      (∫ s in (0 : ℝ)..t,
        graphVerticalDerivative (graphVerticalDerivative ψ) (x+s,verticalFlow ψ hψ x s z)*
          verticalJacobian ψ hψ x s z) z := by
  let F : ℝ × ℝ → ℝ := fun p => graphVerticalDerivative ψ (x+p.2,verticalFlow ψ hψ x p.2 p.1)
  have hD := graphVerticalDerivative_contDiff_one ψ hSmooth
  have hV : ContDiff ℝ 1 (fun p : ℝ × ℝ => verticalFlow ψ hψ x p.2 p.1) := by
    exact ((intrinsicFlow_contDiff ψ hψ (n := 0) (hSmooth.of_le (by norm_num))).comp
      (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))).snd
  have hF : ContDiff ℝ 1 F := hD.comp ((contDiff_const.add contDiff_snd).prodMk hV)
  have hpartial (s : ℝ) : fderiv ℝ (fun u => F (u,s)) z =
      (graphVerticalDerivative (graphVerticalDerivative ψ) (x+s,verticalFlow ψ hψ x s z)*
        verticalJacobian ψ hψ x s z) • (1 : ℝ →L[ℝ] ℝ) := by
    have hd := verticalFlow_comp_hasDerivAt ψ hψ (hSmooth.of_le (by norm_num))
      (graphVerticalDerivative ψ) x s z (hD.differentiable (by norm_num) _)
    rw [hd.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    change u*_ = _*u
    ring
  have hi := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (f := fun u s => F (u,s)) (x₀ := z)
    (u := (univ : Set ℝ)) (a := 0) (b := t) univ_mem hF.contDiffOn
  simp_rw [hpartial] at hi
  rw [intervalIntegral.integral_smul_const] at hi
  have hi' := hi.hasDerivAt
  change HasDerivAt (fun u => ∫ s in (0 : ℝ)..t, F (u,s))
    ((∫ s in (0 : ℝ)..t,
      graphVerticalDerivative (graphVerticalDerivative ψ) (x+s,verticalFlow ψ hψ x s z)*
        verticalJacobian ψ hψ x s z)*(1 : ℝ)) z at hi'
  simpa only [F,mul_one] using hi'


/-- The actual second central derivative of the actual characteristic
flow, written as the derivative of its genuine Jacobian. -/
theorem verticalJacobian_hasDerivAt (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 2 ψ) (x t z : ℝ) :
    HasDerivAt (verticalJacobian ψ hψ x t)
      (-verticalJacobian ψ hψ x t z*
        (∫ s in (0 : ℝ)..t,
          graphVerticalDerivative (graphVerticalDerivative ψ) (x+s,verticalFlow ψ hψ x s z)*
            verticalJacobian ψ hψ x s z)) z := by
  have hi := (integratedVerticalDerivative_hasDerivAt ψ hψ hSmooth x t z).neg.exp
  simp only [Pi.neg_def] at hi
  convert hi using 1
  · funext u
    exact verticalJacobian_eq_exp_integral ψ hψ (hSmooth.of_le (by norm_num)) x t u
  · rw [verticalJacobian_eq_exp_integral ψ hψ (hSmooth.of_le (by norm_num)) x t z]
    ring

#print axioms verticalFlow_comp_hasDerivAt
#print axioms integratedVerticalDerivative_hasDerivAt
#print axioms verticalJacobian_hasDerivAt

end
end RicciVerification.L1Endpoint
