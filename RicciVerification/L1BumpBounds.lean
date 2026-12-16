module

public import RicciVerification.L1BumpVertical
public import RicciVerification.L1DerivativeSupport

/-! Genuine first-derivative scale bounds of an actual characteristic
bump. The intrinsic bound is global; the vertical bound uses its proved
support and the actual small-time inverse Jacobian. No bound for the
recursively constructed graph is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual global intrinsic derivative scale A/W. -/
theorem characteristicBump_intrinsic_bound (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {C : ℝ} (hβx : ∀ u, |fderiv ℝ β u ((1 : ℝ),0)| ≤ C) (w : ℝ × ℝ) :
    |graphIntrinsicDerivative ψ (characteristicBump ψ hψ q A W H β) w| ≤ |A/W| * C := by
  let st := (intrinsicChartHomeomorph ψ hψ q).symm w
  have he : intrinsicChart ψ hψ q st = w :=
    (intrinsicChartHomeomorph ψ hψ q).apply_symm_apply w
  rw [← he,characteristicBump_intrinsicDerivative ψ hψ hSmooth q st A W H hβ,abs_mul]
  exact mul_le_mul_of_nonneg_left (hβx _) (abs_nonneg (A/W))

/-- Actual vertical derivative scale A/H, uniform in every world point.
Outside the true tile the derivative vanishes by a local-minimum proof;
inside it the genuine inverse time has magnitude at most W. -/
theorem characteristicBump_vertical_bound (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ)
    (q : ℝ × ℝ) (A W H : ℝ) (hA : 0 ≤ A) (hW : 0 < W) (hH : 0 < H)
    (hsize : (K : ℝ)*W ≤ Real.log 2) {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβ0 : ∀ u, 0 ≤ β u)
    (hβs : Function.support β ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    {C : ℝ} (hβz : ∀ u, |graphVerticalDerivative β u| ≤ C) (w : ℝ × ℝ) :
    |graphVerticalDerivative (characteristicBump ψ hψ q A W H β) w| ≤ 2*|A/H| * C := by
  have hC : 0 ≤ C := (abs_nonneg (graphVerticalDerivative β (0,0))).trans (hβz (0,0))
  have hnonneg (u : ℝ × ℝ) : 0 ≤ characteristicBump ψ hψ q A W H β u :=
    mul_nonneg hA (hβ0 _)
  by_cases hw : characteristicBump ψ hψ q A W H β w = 0
  · have hz := nonnegative_fderiv_zero (characteristicBump ψ hψ q A W H β) hnonneg w hw
    unfold graphVerticalDerivative
    rw [hz]
    change |(0 : ℝ)| ≤ 2*|A/H| * C
    rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hC
  · have htile := characteristicBump_support_tile ψ hψ q.1 q.2 A W H hW hH hβs hw
    have hmem := (mem_characteristicTile ψ hψ q.1 W q.2 H w).1 htile
    have habs : |q.1-w.1| ≤ W := by
      rw [abs_of_nonpos (by linarith [hmem.1.1])]
      linarith [hmem.1.2]
    have ht : (K : ℝ)*|q.1-w.1| ≤ Real.log 2 :=
      (mul_le_mul_of_nonneg_left habs K.coe_nonneg).trans hsize
    have hj := (verticalJacobian_small_time ψ hψ hSmooth w.1 (q.1-w.1) w.2 ht).2
    rw [characteristicBump_verticalDerivative ψ hψ hSmooth q A W H hβ,
      abs_mul,abs_mul,abs_of_nonneg (verticalJacobian_nonneg ψ hψ w.1 (q.1-w.1) w.2)]
    calc
      _ ≤ |A/H| * 2*C := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
          (hβz _) (abs_nonneg _) (by positivity)
      _ = 2*|A/H| * C := by ring

#print axioms characteristicBump_intrinsic_bound
#print axioms characteristicBump_vertical_bound

end
end RicciVerification.L1Endpoint
