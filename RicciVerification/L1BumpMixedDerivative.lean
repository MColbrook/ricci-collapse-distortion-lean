module

public import RicciVerification.L1BumpSecondBounds

/-! Actual mixed vertical/intrinsic derivative of the inserted concrete
bump. Its intrinsic derivative is another genuine characteristic bump,
with base function the actual first horizontal base partial. Reusing the
proved true vertical derivative gives the exact mixed jet and its global
scale bound. No mixed graph-stage estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma baseCharacteristicBump_intrinsic_as_bump (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) :
    graphIntrinsicDerivative ψ (characteristicBump ψ hψ q A W H baseBumpFunction) =
      characteristicBump ψ hψ q (A/W) W H (baseBumpPartial 0) := by
  funext w
  let st := (intrinsicChartHomeomorph ψ hψ q).symm w
  have he : intrinsicChart ψ hψ q st = w :=
    (intrinsicChartHomeomorph ψ hψ q).apply_symm_apply w
  rw [←he,characteristicBump_intrinsicDerivative ψ hψ hSmooth q st A W H
    (baseBumpFunction_contDiff.of_le (by simp)),characteristicBump_apply_chart]
  simp [baseBumpPartial,bumpDirection]

/-- Exact actual vertical derivative of the actual intrinsic derivative. -/
theorem baseCharacteristicBump_verticalIntrinsicDerivative (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) (w : ℝ × ℝ) :
    graphVerticalDerivative (graphIntrinsicDerivative ψ
      (characteristicBump ψ hψ q A W H baseBumpFunction)) w =
      (A/(W*H))*verticalJacobian ψ hψ w.1 (q.1-w.1) w.2*
        baseBumpSecondPartial 0 1 (inverseBumpCoordinates ψ hψ q W H w) := by
  rw [baseCharacteristicBump_intrinsic_as_bump ψ hψ hSmooth q A W H,
    characteristicBump_verticalDerivative ψ hψ hSmooth q (A/W) W H
      ((baseBumpPartial_contDiff 0).of_le (by simp)),div_div]
  have he (u : ℝ × ℝ) : graphVerticalDerivative (baseBumpPartial 0) u = baseBumpSecondPartial 0 1 u := by
    simp [graphVerticalDerivative,baseBumpSecondPartial,bumpDirection]
  rw [he]
  rfl

/-- Genuine mixed-jet support in the true characteristic tile. -/
theorem baseCharacteristicBump_mixed_support_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (q : ℝ × ℝ) (A : ℝ)
    {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Function.support (graphVerticalDerivative (graphIntrinsicDerivative ψ
      (characteristicBump ψ hψ q A W H baseBumpFunction))) ⊆
      characteristicTile ψ hψ q.1 W q.2 H := by
  intro w hw
  by_cases hu : inverseBumpCoordinates ψ hψ q W H w ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · exact inverseBumpCoordinates_mem_tile ψ hψ q hW hH w hu
  · have hz : baseBumpSecondPartial 0 1 (inverseBumpCoordinates ψ hψ q W H w) = 0 := by
      by_contra hn
      exact hu (baseBumpSecondPartial_tsupport_unit 0 1 (subset_tsupport _ hn))
    exact False.elim (hw (by
      rw [baseCharacteristicBump_verticalIntrinsicDerivative ψ hψ hSmooth,hz,mul_zero]))

/-- Actual global mixed-jet scale2|A/(WH)|C, with no cell-count loss or
unproved inverse-Jacobian bound. -/
theorem baseCharacteristicBump_mixed_bound (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (q : ℝ × ℝ) (A : ℝ)
    {W H C : ℝ} (hW : 0 < W) (hH : 0 < H) (hC : 0 ≤ C)
    (hsize : (K : ℝ)*W ≤ Real.log 2)
    (hsecond : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C) (w : ℝ × ℝ) :
    |graphVerticalDerivative (graphIntrinsicDerivative ψ
      (characteristicBump ψ hψ q A W H baseBumpFunction)) w| ≤ 2*|A/(W*H)| * C := by
  by_cases ht : w ∈ characteristicTile ψ hψ q.1 W q.2 H
  · have hm := (mem_characteristicTile ψ hψ q.1 W q.2 H w).1 ht
    have habs : |q.1-w.1| ≤ W := by
      rw [abs_of_nonpos (by linarith [hm.1.1])]
      linarith [hm.1.2]
    have hst : (K : ℝ)*|q.1-w.1| ≤ Real.log 2 :=
      (mul_le_mul_of_nonneg_left habs K.coe_nonneg).trans hsize
    have hJ := (verticalJacobian_small_time ψ hψ hSmooth w.1 (q.1-w.1) w.2 hst).2
    rw [baseCharacteristicBump_verticalIntrinsicDerivative ψ hψ hSmooth,abs_mul,abs_mul,
      abs_of_nonneg (verticalJacobian_nonneg ψ hψ w.1 (q.1-w.1) w.2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hJ (abs_nonneg (A/(W*H))))
      (hsecond (inverseBumpCoordinates ψ hψ q W H w))
      (abs_nonneg (baseBumpSecondPartial 0 1 (inverseBumpCoordinates ψ hψ q W H w)))
      (show 0 ≤ |A/(W*H)| * 2 by positivity)
    nlinarith only [hh]
  · have hz : graphVerticalDerivative (graphIntrinsicDerivative ψ
        (characteristicBump ψ hψ q A W H baseBumpFunction)) w = 0 := by
      by_contra hn
      exact ht (baseCharacteristicBump_mixed_support_tile ψ hψ hSmooth q A hW hH hn)
    rw [hz,abs_zero]
    positivity

#print axioms baseCharacteristicBump_intrinsic_as_bump
#print axioms baseCharacteristicBump_verticalIntrinsicDerivative
#print axioms baseCharacteristicBump_mixed_support_tile
#print axioms baseCharacteristicBump_mixed_bound

end
end RicciVerification.L1Endpoint
