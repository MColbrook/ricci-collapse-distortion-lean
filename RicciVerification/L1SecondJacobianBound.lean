module

public import RicciVerification.L1SecondJacobian

/-! Quantitative small-time bound for the actual second vertical
characteristic derivative. Its hypothesis is an actual pointwise bound
on the original graph's second vertical partial; no bound for a symbolic
Jacobian is assumed. The source-stage second-partial induction remains
a separate obligation. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
open scoped NNReal ContDiff Interval
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Genuine second derivative bound4B|t| at the proved half-to-two
Jacobian time scale, for either sign of characteristic time. -/
theorem verticalJacobian_deriv_small_time_bound (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 2 ψ) {B : ℝ} (hB : 0 ≤ B)
    (hsecond : ∀ q, |graphVerticalDerivative (graphVerticalDerivative ψ) q| ≤ B)
    (x t z : ℝ) (hsize : (K : ℝ)*|t| ≤ Real.log 2) :
    |deriv (verticalJacobian ψ hψ x t) z| ≤ 4*B*|t| := by
  have hC1 : ContDiff ℝ 1 ψ := hSmooth.of_le (by norm_num)
  have hJ := (verticalJacobian_small_time ψ hψ hC1 x t z hsize).2
  have hi : |∫ s in (0 : ℝ)..t,
      graphVerticalDerivative (graphVerticalDerivative ψ) (x+s,verticalFlow ψ hψ x s z)*
        verticalJacobian ψ hψ x s z| ≤ (2*B)*|t| := by
    have hb (s : ℝ) (hs : s ∈ Ι (0 : ℝ) t) :
        ‖graphVerticalDerivative (graphVerticalDerivative ψ) (x+s,verticalFlow ψ hψ x s z)*
          verticalJacobian ψ hψ x s z‖ ≤ 2*B := by
      have hs' := uIoc_subset_uIcc hs
      have hmin : -|t| ≤ min (0 : ℝ) t := le_min (by linarith [abs_nonneg t]) (neg_abs_le t)
      have hmax : max (0 : ℝ) t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
      have habs : |s| ≤ |t| := abs_le.mpr ⟨hmin.trans hs'.1,hs'.2.trans hmax⟩
      have hst : (K : ℝ)*|s| ≤ Real.log 2 :=
        (mul_le_mul_of_nonneg_left habs K.coe_nonneg).trans hsize
      have hj := (verticalJacobian_small_time ψ hψ hC1 x s z hst).2
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (verticalJacobian_nonneg ψ hψ x s z)]
      have hh := mul_le_mul (hsecond (x+s,verticalFlow ψ hψ x s z)) hj
        (verticalJacobian_nonneg ψ hψ x s z) hB
      nlinarith only [hh]
    simpa only [Real.norm_eq_abs,sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [(verticalJacobian_hasDerivAt ψ hψ hSmooth x t z).deriv,abs_mul,abs_neg,
    abs_of_nonneg (verticalJacobian_nonneg ψ hψ x t z)]
  have hh := mul_le_mul hJ hi (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hh]

#print axioms verticalJacobian_deriv_small_time_bound

end
end RicciVerification.L1Endpoint
