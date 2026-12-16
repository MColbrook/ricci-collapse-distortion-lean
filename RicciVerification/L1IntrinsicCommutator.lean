module

public import RicciVerification.L1AdaptedNorm
public import RicciVerification.L1SecondJacobian
public import TauCeti.Analysis.Calculus.SecondDerivative

/-! The genuine differential commutator of the source field (1,-ψ)
with the vertical coordinate derivative. Reuse with attribution:
Tau Ceti's actual C2 mixed directional derivative symmetry (Apache-2.0).
All coefficients are derivatives of the actual graph; no Lie-bracket
identity or adapted derivative estimate is postulated. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual identity Dψ(∂z f)=∂z(Dψ f)+(∂zψ)(∂z f), with its correct
positive commutator sign for the source field (1,-ψ). -/
theorem graphIntrinsicDerivative_vertical_commutator (ψ f : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 2 f) (q : ℝ × ℝ) :
    graphIntrinsicDerivative ψ (graphVerticalDerivative f) q =
      graphVerticalDerivative (graphIntrinsicDerivative ψ f) q+
        graphVerticalDerivative ψ q*graphVerticalDerivative f q := by
  let Xf : ℝ × ℝ → ℝ := fun w => fderiv ℝ f w ((1 : ℝ),0)
  let Zf := graphVerticalDerivative f
  have hX : ContDiff ℝ 1 Xf :=
    (hf.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hZ : ContDiff ℝ 1 Zf := graphVerticalDerivative_contDiff_one f hf
  have hI : graphIntrinsicDerivative ψ f = Xf-ψ*Zf := by
    funext w
    have hh := graph_derivative_decomposition ψ f w ((1 : ℝ),0)
    change graphIntrinsicDerivative ψ f w = fderiv ℝ f w (1,0)-ψ w*graphVerticalDerivative f w
    nlinarith only [hh]
  have hsub : graphVerticalDerivative (Xf-ψ*Zf) q = graphVerticalDerivative Xf q-
      graphVerticalDerivative (ψ*Zf) q := by
    unfold graphVerticalDerivative
    have hd := ((hX.differentiable (by norm_num) q).hasFDerivAt.sub
      (((hψ.mul hZ).differentiable (by norm_num) q).hasFDerivAt)).fderiv
    have ha := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T ((0 : ℝ),1)) hd
    simpa [Pi.sub_def,Pi.mul_def] using ha
  have hmul : graphVerticalDerivative (ψ*Zf) q =
      ψ q*graphVerticalDerivative Zf q+Zf q*graphVerticalDerivative ψ q := by
    unfold graphVerticalDerivative
    rw [fderiv_mul (hψ.differentiable (by norm_num) q) (hZ.differentiable (by norm_num) q)]
    rfl
  have hcomm : graphVerticalDerivative Xf q = fderiv ℝ Zf q ((1 : ℝ),0) := by
    exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt (by simp)
      ((1 : ℝ),0) ((0 : ℝ),1)
  have hdecomp := graph_derivative_decomposition ψ Zf q ((1 : ℝ),0)
  rw [hI,hsub,hmul,hcomm]
  change graphIntrinsicDerivative ψ Zf q =
    fderiv ℝ Zf q (1,0)-(ψ q*graphVerticalDerivative Zf q+Zf q*graphVerticalDerivative ψ q)+
      graphVerticalDerivative ψ q*Zf q
  nlinarith only [hdecomp]

#print axioms graphIntrinsicDerivative_vertical_commutator

end
end RicciVerification.L1Endpoint
