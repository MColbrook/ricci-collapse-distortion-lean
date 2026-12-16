module

public import RicciVerification.L1BumpVertical
public import RicciVerification.L1SecondJacobian

/-! Exact second vertical derivative of the actual inserted bump. The
inverse factor and its derivative are those of the genuine backward
characteristic flow. Arbitrary real scales are permitted by total real
division; positivity is needed only in later quantitative estimates. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual second vertical bump derivative, including the inverse-flow
second variation and the base-bump second partial. -/
theorem characteristicBump_verticalSecondDerivative (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 2 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (w : ℝ × ℝ) :
    graphVerticalDerivative (graphVerticalDerivative (characteristicBump ψ hψ q A W H β)) w =
      (A/H)*(
        deriv (verticalJacobian ψ hψ w.1 (q.1-w.1)) w.2*
          graphVerticalDerivative β ((w.1-q.1)/W,
            (verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2)/H)+
        ((verticalJacobian ψ hψ w.1 (q.1-w.1) w.2)^2/H)*
          graphVerticalDerivative (graphVerticalDerivative β) ((w.1-q.1)/W,
            (verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2)/H)) := by
  let s := q.1-w.1
  let J := verticalJacobian ψ hψ w.1 s w.2
  let J' := deriv (verticalJacobian ψ hψ w.1 s) w.2
  let ξ (r : ℝ) : ℝ × ℝ := ((w.1-q.1)/W,
    (verticalFlow ψ hψ w.1 s (w.2+r)-q.2)/H)
  have hψ1 : ContDiff ℝ 1 ψ := hSmooth.of_le (by norm_num)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 (characteristicBump ψ hψ q A W H β) :=
    characteristicBump_contDiff ψ hψ (n := 1) hSmooth q A W H hβ
  have hD1 := graphVerticalDerivative_contDiff_one _ hB2
  have hi : HasDerivAt (fun r : ℝ => (w.1,w.2+r)) ((0 : ℝ),1) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) w.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add w.2)
  have hd1 : HasDerivAt
      (fun r : ℝ => graphVerticalDerivative (characteristicBump ψ hψ q A W H β) (w.1,w.2+r))
      (graphVerticalDerivative (graphVerticalDerivative (characteristicBump ψ hψ q A W H β)) w)
      (0 : ℝ) := by
    simpa only [Function.comp_def,add_zero,graphVerticalDerivative] using
      ((hD1.differentiable (by norm_num) (w.1,w.2+(0 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi)
  have hfun : (fun r : ℝ => graphVerticalDerivative (characteristicBump ψ hψ q A W H β) (w.1,w.2+r)) =
      (fun r : ℝ => (A/H)*(verticalJacobian ψ hψ w.1 s (w.2+r)*graphVerticalDerivative β (ξ r))) := by
    funext r
    rw [characteristicBump_verticalDerivative ψ hψ hψ1 q A W H hβ1]
    change (A/H)*verticalJacobian ψ hψ w.1 s (w.2+r)*graphVerticalDerivative β (ξ r) = _
    ring
  rw [hfun] at hd1
  have hJ0 : HasDerivAt (fun r : ℝ => verticalJacobian ψ hψ w.1 s (w.2+r)) J' (0 : ℝ) := by
    have hh := ((verticalJacobian_hasDerivAt ψ hψ hSmooth w.1 s (w.2+(0 : ℝ))).differentiableAt.hasDerivAt).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add w.2)
    simpa only [Function.comp_def,add_zero,mul_one,J'] using hh
  have hV0 : HasDerivAt (fun r : ℝ => verticalFlow ψ hψ w.1 s (w.2+r)) J (0 : ℝ) := by
    have hh := (verticalFlow_hasDerivAt ψ hψ hψ1 w.1 s (w.2+(0 : ℝ))).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add w.2)
    simpa only [Function.comp_def,add_zero,mul_one,J] using hh
  have hξ : HasDerivAt ξ ((0 : ℝ),J/H) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) ((w.1-q.1)/W)).prodMk ((hV0.sub_const q.2).div_const H)
  have hDβ := graphVerticalDerivative_contDiff_one β hβ
  have hdβ := (hDβ.differentiable (by norm_num) (ξ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hξ
  have hv : ((0 : ℝ),J/H) = (J/H) • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext
    · change 0 = (J/H)*0
      ring
    · change J/H = (J/H)*1
      ring
  have hD0 : HasDerivAt (fun r : ℝ => graphVerticalDerivative β (ξ r))
      ((J/H)*graphVerticalDerivative (graphVerticalDerivative β) (ξ 0)) (0 : ℝ) := by
    simpa only [Function.comp_def,hv,map_smul,smul_eq_mul,graphVerticalDerivative] using hdβ
  have he := hd1.unique ((hJ0.mul hD0).const_mul (A/H))
  simp only [ξ,add_zero] at he
  change graphVerticalDerivative (graphVerticalDerivative (characteristicBump ψ hψ q A W H β)) w =
    (A/H)*(J'*graphVerticalDerivative β ((w.1-q.1)/W,
      (verticalFlow ψ hψ w.1 s w.2-q.2)/H)+(J^2/H)*
      graphVerticalDerivative (graphVerticalDerivative β) ((w.1-q.1)/W,
        (verticalFlow ψ hψ w.1 s w.2-q.2)/H))
  exact he.trans (by dsimp only [J,J'];ring)

#print axioms characteristicBump_verticalSecondDerivative

end
end RicciVerification.L1Endpoint
