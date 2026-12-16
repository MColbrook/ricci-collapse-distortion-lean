module

public import RicciVerification.L1GridMixedDerivative
public import RicciVerification.L1IncrementCancellation
public import RicciVerification.L1SourceSecondDerivative
public import RicciVerification.L1IntrinsicCommutator

/-! Genuine adapted derivatives of the actual nonlinear source
increment. Product differentiation and the proved actual commutator
identify every coefficient with an ordinary derivative of ψ or β. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicIncrement_intrinsicDerivative {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : ContDiff ℝ 2 β) (q : ℝ × ℝ) :
    graphIntrinsicDerivative ψ (intrinsicIncrement ψ β) q =
      graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ β) q-
        (β q*graphIntrinsicDerivative ψ (graphVerticalDerivative (ψ+β)) q+
          graphIntrinsicDerivative ψ β q*graphVerticalDerivative (ψ+β) q) := by
  have he : intrinsicIncrement ψ β = graphIntrinsicDerivative ψ β-
      β*graphVerticalDerivative (ψ+β) := by
    funext w
    exact graphIntrinsicDerivative_correction (hψ.differentiable (by norm_num) w)
      (hβ.differentiable (by norm_num) w)
  have hI := (graphIntrinsicDerivative_contDiff_one ψ β (hψ.of_le (by norm_num)) hβ).differentiable (by norm_num) q
  have hB := hβ.differentiable (by norm_num) q
  have hZ := (graphVerticalDerivative_contDiff_one (ψ+β) (hψ.add hβ)).differentiable (by norm_num) q
  rw [he]
  change (fderiv ℝ (graphIntrinsicDerivative ψ β-β*graphVerticalDerivative (ψ+β)) q) (intrinsicField ψ q) =
    (fderiv ℝ (graphIntrinsicDerivative ψ β) q) (intrinsicField ψ q)-
      (β q*(fderiv ℝ (graphVerticalDerivative (ψ+β)) q) (intrinsicField ψ q)+
        (fderiv ℝ β q) (intrinsicField ψ q)*graphVerticalDerivative (ψ+β) q)
  have hd := (hI.hasFDerivAt.sub (hB.hasFDerivAt.mul hZ.hasFDerivAt)).fderiv
  have ha := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (intrinsicField ψ q)) hd
  simpa [Pi.sub_def,Pi.mul_def,mul_comm] using ha

/-- The adapted derivative of the new graph's true vertical partial.
The old intrinsic derivative and the inserted bump mixed partial appear
by actual linearity, with the positive source commutator correction. -/
theorem graphIntrinsicDerivative_newVertical {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : ContDiff ℝ 2 β) (q : ℝ × ℝ) :
    graphIntrinsicDerivative ψ (graphVerticalDerivative (ψ+β)) q =
      graphVerticalDerivative (graphIntrinsicDerivative ψ ψ) q+
        graphVerticalDerivative (graphIntrinsicDerivative ψ β) q+
          graphVerticalDerivative ψ q*graphVerticalDerivative (ψ+β) q := by
  have he : graphIntrinsicDerivative ψ (ψ+β) =
      graphIntrinsicDerivative ψ ψ+graphIntrinsicDerivative ψ β := by
    funext w
    exact graphIntrinsicDerivative_add (hψ.differentiable (by norm_num) w)
      (hβ.differentiable (by norm_num) w)
  rw [graphIntrinsicDerivative_vertical_commutator ψ (ψ+β) (hψ.of_le (by norm_num)) (hψ.add hβ),he,
    graphVerticalDerivative_add_fun
      ((graphIntrinsicDerivative_contDiff_one ψ ψ (hψ.of_le (by norm_num)) hψ).differentiable (by norm_num))
      ((graphIntrinsicDerivative_contDiff_one ψ β (hψ.of_le (by norm_num)) hβ).differentiable (by norm_num))]
  rfl

#print axioms intrinsicIncrement_intrinsicDerivative
#print axioms graphIntrinsicDerivative_newVertical

end
end RicciVerification.L1Endpoint
