module

public import RicciVerification.L1BumpMixedDerivative

/-! Actual second intrinsic derivative of the concrete inverse-flow
bump. The source vector field transports only the characteristic time,
so both derivatives are actual horizontal base-bump derivatives. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma characteristicBump_intrinsic_as_bump_general (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β) :
    graphIntrinsicDerivative ψ (characteristicBump ψ hψ q A W H β) =
      characteristicBump ψ hψ q (A/W) W H (fun u => fderiv ℝ β u ((1 : ℝ),0)) := by
  funext w
  let st := (intrinsicChartHomeomorph ψ hψ q).symm w
  have he : intrinsicChart ψ hψ q st = w :=
    (intrinsicChartHomeomorph ψ hψ q).apply_symm_apply w
  rw [←he,characteristicBump_intrinsicDerivative ψ hψ hSmooth q st A W H hβ,
    characteristicBump_apply_chart]

/-- Exact iterated actual derivative, valid also at zero real scales by
the total division convention used in the actual bump definition. -/
theorem baseCharacteristicBump_intrinsicSecondDerivative (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) (w : ℝ × ℝ) :
    graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ
      (characteristicBump ψ hψ q A W H baseBumpFunction)) w =
      (A/W^2)*baseBumpSecondPartial 0 0 (inverseBumpCoordinates ψ hψ q W H w) := by
  rw [baseCharacteristicBump_intrinsic_as_bump ψ hψ hSmooth q A W H,
    characteristicBump_intrinsic_as_bump_general ψ hψ hSmooth q (A/W) W H
      ((baseBumpPartial_contDiff 0).of_le (by simp))]
  change ((A/W)/W)*baseBumpSecondPartial 0 0 (inverseBumpCoordinates ψ hψ q W H w) = _
  rw [div_div,pow_two]

/-- The actual second intrinsic derivative has true tile support. -/
theorem baseCharacteristicBump_intrinsicSecond_support_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (q : ℝ × ℝ) (A : ℝ)
    {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Function.support (graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ
      (characteristicBump ψ hψ q A W H baseBumpFunction))) ⊆
      characteristicTile ψ hψ q.1 W q.2 H := by
  intro w hw
  by_cases hu : inverseBumpCoordinates ψ hψ q W H w ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · exact inverseBumpCoordinates_mem_tile ψ hψ q hW hH w hu
  · have hz : baseBumpSecondPartial 0 0 (inverseBumpCoordinates ψ hψ q W H w) = 0 := by
      by_contra hn
      exact hu (baseBumpSecondPartial_tsupport_unit 0 0 (subset_tsupport _ hn))
    exact False.elim (hw (by
      rw [baseCharacteristicBump_intrinsicSecondDerivative ψ hψ hSmooth,hz,mul_zero]))

/-- Actual global intrinsic second-jet scale |A/W²|C. No graph derivative
coefficient or Jacobian estimate is required for this exact direction. -/
theorem baseCharacteristicBump_intrinsicSecond_bound (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) {C : ℝ}
    (hsecond : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C) (w : ℝ × ℝ) :
    |graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ
      (characteristicBump ψ hψ q A W H baseBumpFunction)) w| ≤ |A/W^2| * C := by
  rw [baseCharacteristicBump_intrinsicSecondDerivative ψ hψ hSmooth,abs_mul]
  exact mul_le_mul_of_nonneg_left (hsecond _) (abs_nonneg _)

#print axioms characteristicBump_intrinsic_as_bump_general
#print axioms baseCharacteristicBump_intrinsicSecondDerivative
#print axioms baseCharacteristicBump_intrinsicSecond_support_tile
#print axioms baseCharacteristicBump_intrinsicSecond_bound

end
end RicciVerification.L1Endpoint
