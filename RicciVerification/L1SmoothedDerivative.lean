module

public import RicciVerification.L1ScaledKernel
public import RicciVerification.L1IntrinsicDerivative

/-! The exact X-direction chain rule for actual smoothed graph cuts.
The shear path is the real-coordinate lift of the already proved X
action (b,x,c)↦(b,x+t,c-t b). No coarea or distributional identity is
assumed. This local calculation will be integrated on the true state
space after periodic smooth graphs are supplied. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

def graphShearPath (b : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (q.1+t,q.2-t*b)

lemma graphShearPath_hasDerivAt (b : ℝ) (q : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (graphShearPath b q) ((1 : ℝ),-b) t := by
  change HasDerivAt (fun s : ℝ => (q.1+s,q.2-s*b)) ((1 : ℝ),-b) t
  simpa only [graphShearPath,one_mul,zero_sub,Pi.sub_def,id_eq] using
    ((hasDerivAt_id t).const_add q.1).prodMk
      ((hasDerivAt_const t q.2).sub ((hasDerivAt_id t).mul_const b))

/-- The actual smooth graph cut's X derivative, with the exact source
intrinsic derivative and its vanishing-width vertical correction. -/
theorem smoothedFiber_along_shear_hasDerivAt (ψ : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (ε b : ℝ) (q : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => smoothedFiber ε (ψ (graphShearPath b q s)) b)
      (-scaledTransitionKernel ε (ψ (graphShearPath b q t)) b*
        (graphIntrinsicDerivative ψ ψ (graphShearPath b q t)+
          (ψ (graphShearPath b q t)-b)*graphVerticalDerivative ψ (graphShearPath b q t))) t := by
  let w := graphShearPath b q t
  have hd : HasDerivAt (fun s => ψ (graphShearPath b q s))
      (graphIntrinsicDerivative (fun _ => b) ψ w) t := by
    simpa only [Function.comp_def,graphIntrinsicDerivative,intrinsicField,w] using
      ((hψ.differentiable (by norm_num) w).hasFDerivAt.comp_hasDerivAt t
        (graphShearPath_hasDerivAt b q t))
  have he := graphIntrinsicDerivative_change_field (fun _ => b) ψ ψ w
  rw [he] at hd
  have ha := ((hasDerivAt_const t b).sub hd).div_const ε
  have hout := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by norm_num) ((b-ψ w)/ε)).hasDerivAt.comp t ha
  convert hout using 1
  · rfl
  · dsimp [scaledTransitionKernel,transitionKernel,w]
    ring

/-- Pointwise actual norm estimate whose b-integral has main term |Dψ ψ|
and an error proportional to ε|∂zψ| by the proved kernel moment. -/
theorem smoothedFiber_shear_derivative_bound (ψ : ℝ × ℝ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (b : ℝ) (w : ℝ × ℝ) :
    ‖-scaledTransitionKernel ε (ψ w) b*
        (graphIntrinsicDerivative ψ ψ w+(ψ w-b)*graphVerticalDerivative ψ w)‖ ≤
      scaledTransitionKernel ε (ψ w) b*
        (|graphIntrinsicDerivative ψ ψ w|+|b-ψ w| * |graphVerticalDerivative ψ w|) := by
  rw [Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_nonneg (scaledTransitionKernel_nonneg hε (ψ w) b)]
  apply mul_le_mul_of_nonneg_left ?_ (scaledTransitionKernel_nonneg hε (ψ w) b)
  calc
    _ ≤ |graphIntrinsicDerivative ψ ψ w|+|(ψ w-b)*graphVerticalDerivative ψ w| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_sub_comm (ψ w) b]

#print axioms graphShearPath_hasDerivAt
#print axioms smoothedFiber_along_shear_hasDerivAt
#print axioms smoothedFiber_shear_derivative_bound

end
end RicciVerification.L1Endpoint
