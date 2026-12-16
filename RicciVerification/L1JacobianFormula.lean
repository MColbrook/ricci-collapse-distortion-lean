module

public import RicciVerification.L1ScalarCharacteristic
public import TauCeti.Analysis.ODE.VariationalEquation

/-! Exact variational formula for the genuine vertical characteristic
Jacobian, for positive and negative times. Reuse with attribution:
Tau Ceti contributors' actual nonautonomous variational equation and
scalar propagator (Apache-2.0) identify the Frechet derivative. The
coefficient is the actual vertical derivative of the original graph,
with joint continuity already proved in L1ScalarCharacteristic. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- The actual source characteristic Jacobian is the exponential of the
integrated actual vertical derivative, with the correct minus sign. -/
theorem verticalJacobian_eq_exp_integral (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (x t z : ℝ) :
    verticalJacobian ψ hψ x t z = Real.exp
      (-(∫ s in (0 : ℝ)..t, graphVerticalDerivative ψ (x+s,verticalFlow ψ hψ x s z))) := by
  let v := scalarCharacteristicField ψ x
  let hvc := scalarCharacteristicField_time_continuous ψ hψ x
  let hv := scalarCharacteristicField_lipschitz ψ hψ x
  let γ : ℝ → ℝ := ODE.nonautonomousSolution v hvc hv 0 z
  have hγ : Continuous γ := ODE.continuous_nonautonomousSolution_apply v hvc hv 0 z
  have hd : ∀ s, Differentiable ℝ (v s) :=
    fun s u => (scalarCharacteristicField_hasDerivAt ψ hSmooth x s u).differentiableAt
  have hdc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (v p.1) p.2) :=
    scalarCharacteristicField_fderiv_continuous ψ hSmooth x
  have hfun : verticalFlow ψ hψ x t = fun u => ODE.nonautonomousSolution v hvc hv 0 u t :=
    funext fun u => verticalFlow_eq_nonautonomous ψ hψ x u t
  have hcoef : (fun s => fderiv ℝ (v s) (γ s)) =
      (fun s => (-graphVerticalDerivative ψ (x+s,γ s)) • (1 : ℝ →L[ℝ] ℝ)) :=
    funext fun s => scalarCharacteristicField_fderiv ψ hSmooth x s (γ s)
  have hc : Continuous (fun s => -graphVerticalDerivative ψ (x+s,γ s)) :=
    ((graphVerticalDerivative_continuous ψ hSmooth).comp
      ((continuous_const.add continuous_id).prodMk hγ)).neg
  change (fderiv ℝ (verticalFlow ψ hψ x t) z) (1 : ℝ) = _
  rw [hfun,ODE.fderiv_nonautonomousSolution hvc hv hd hdc 0 z t]
  change TauCeti.propagator (fun s => fderiv ℝ (v s) (γ s)) t 0 (1 : ℝ) = _
  rw [hcoef]
  have he := hc.continuousOn.propagator_ofReal_smul_one (𝕜 := ℝ) (E := ℝ) (s := 0) (t := t)
  simp only [RCLike.ofReal_real_eq_id,id_eq] at he
  rw [he]
  change Real.exp (∫ s in (0 : ℝ)..t, -graphVerticalDerivative ψ (x+s,γ s))*(1 : ℝ) = _
  rw [mul_one]
  congr 1
  rw [intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact congrArg (fun u : ℝ => graphVerticalDerivative ψ (x+s,u))
    (verticalFlow_eq_nonautonomous ψ hψ x z s).symm

#print axioms verticalJacobian_eq_exp_integral

end
end RicciVerification.L1Endpoint
