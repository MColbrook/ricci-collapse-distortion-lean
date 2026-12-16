module

public import RicciVerification.L1CharacteristicBump
public import RicciVerification.L1FlowJacobian

/-! Actual vertical derivative of the inserted characteristic bump.
The inverse-chart factor is the genuine inverse-flow Jacobian, not an
independent coefficient. This supplies the vertical scale needed for the
quantitative source-graph derivative induction. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicChart_inverse_mk (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q w : ℝ × ℝ) :
    (intrinsicChartHomeomorph ψ hψ q).symm w =
      (w.1-q.1,verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2) := rfl

/-- The genuine vertical partial of the actual inserted bump, for every
world point and both signs of inverse characteristic time. -/
theorem characteristicBump_verticalDerivative (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (w : ℝ × ℝ) :
    graphVerticalDerivative (characteristicBump ψ hψ q A W H β) w =
      (A/H)*verticalJacobian ψ hψ w.1 (q.1-w.1) w.2*
        graphVerticalDerivative β ((w.1-q.1)/W,
          (verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2)/H) := by
  let J := verticalJacobian ψ hψ w.1 (q.1-w.1) w.2
  have hB := characteristicBump_contDiff ψ hψ (n := 0) hSmooth q A W H hβ
  have hb0 : DifferentiableAt ℝ (characteristicBump ψ hψ q A W H β)
      (w.1,w.2+(0 : ℝ)) := by
    simpa only [add_zero] using (hB.differentiable (by norm_num)) w
  have hi : HasDerivAt (fun r : ℝ => (w.1,w.2+r)) ((0 : ℝ),1) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) w.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add w.2)
  have hd1 : HasDerivAt
      (fun r : ℝ => characteristicBump ψ hψ q A W H β (w.1,w.2+r))
      (graphVerticalDerivative (characteristicBump ψ hψ q A W H β) w) (0 : ℝ) := by
    simpa only [Function.comp_def,add_zero,graphVerticalDerivative] using
      hb0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  have hfun : (fun r : ℝ => characteristicBump ψ hψ q A W H β (w.1,w.2+r)) =
      (fun r : ℝ => A*β ((w.1-q.1)/W,
        (verticalFlow ψ hψ w.1 (q.1-w.1) (w.2+r)-q.2)/H)) := by
    funext r
    change A*β (((intrinsicChartHomeomorph ψ hψ q).symm (w.1,w.2+r)).1/W,
      ((intrinsicChartHomeomorph ψ hψ q).symm (w.1,w.2+r)).2/H) = _
    rw [intrinsicChart_inverse_mk]
  rw [hfun] at hd1
  have hv0 := verticalFlow_hasDerivAt ψ hψ hSmooth w.1 (q.1-w.1) (w.2+(0 : ℝ))
  have hv : HasDerivAt (fun r : ℝ => verticalFlow ψ hψ w.1 (q.1-w.1) (w.2+r)) J (0 : ℝ) := by
    simpa only [Function.comp_def,add_zero,mul_one,one_mul,J] using
      hv0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add w.2)
  have hiβ : HasDerivAt (fun r : ℝ => ((w.1-q.1)/W,
      (verticalFlow ψ hψ w.1 (q.1-w.1) (w.2+r)-q.2)/H)) ((0 : ℝ),J/H) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) ((w.1-q.1)/W)).prodMk ((hv.sub_const q.2).div_const H)
  have hbβ := (hβ.differentiable (by norm_num)
    ((w.1-q.1)/W,(verticalFlow ψ hψ w.1 (q.1-w.1) (w.2+(0 : ℝ))-q.2)/H)).hasFDerivAt
  have hdβ : HasDerivAt (fun r : ℝ => β ((w.1-q.1)/W,
      (verticalFlow ψ hψ w.1 (q.1-w.1) (w.2+r)-q.2)/H))
      (fderiv ℝ β ((w.1-q.1)/W,(verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2)/H)
        ((0 : ℝ),J/H)) (0 : ℝ) := by
    simpa only [Function.comp_def,add_zero] using hbβ.comp_hasDerivAt (0 : ℝ) hiβ
  have he := hd1.unique (hdβ.const_mul A)
  have hvec : ((0 : ℝ),J/H) = (J/H) • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext
    · change (0 : ℝ) = (J/H)*0
      ring
    · change J/H = (J/H)*1
      ring
  rw [hvec,map_smul,smul_eq_mul] at he
  change graphVerticalDerivative (characteristicBump ψ hψ q A W H β) w =
    (A/H)*J*fderiv ℝ β ((w.1-q.1)/W,
      (verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2)/H) ((0 : ℝ),1)
  exact he.trans (by ring)

#print axioms intrinsicChart_inverse_mk
#print axioms characteristicBump_verticalDerivative

end
end RicciVerification.L1Endpoint
