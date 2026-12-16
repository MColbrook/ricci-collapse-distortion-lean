module

public import RicciVerification.L1IntrinsicSmooth
public import RicciVerification.L1IntrinsicOrder
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual vertical Jacobian estimates for characteristic coordinates.
The exponential bounds follow from the proved Picard/Gronwall flow,
its genuine inverse, actual differentiability and noncrossing. They are
not postulated Jacobian functions. Small times give the source interval
[1/2,2] needed for actual tile area comparison. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

def verticalFlow (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x s z : ℝ) : ℝ := (intrinsicFlow ψ hψ (x,z) s).2

def verticalJacobian (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x s z : ℝ) : ℝ := deriv (verticalFlow ψ hψ x s) z

lemma verticalFlow_lipschitz (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s : ℝ) :
    LipschitzWith ⟨Real.exp ((K : ℝ)*|s|),(Real.exp_pos _).le⟩
      (verticalFlow ψ hψ x s) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hh := ODE.dist_globalSolution_le (intrinsicField ψ) (intrinsicField_lipschitz hψ)
    (x,a) (x,b) s
  change dist (intrinsicFlow ψ hψ (x,a) s) (intrinsicFlow ψ hψ (x,b) s) ≤
    dist (x,a) (x,b)*Real.exp ((K : ℝ)*|s|) at hh
  change dist (intrinsicFlow ψ hψ (x,a) s).2 (intrinsicFlow ψ hψ (x,b) s).2 ≤
    Real.exp ((K : ℝ)*|s|)*dist a b
  simpa only [Prod.dist_eq,intrinsicFlow_fst,dist_self,max_eq_right dist_nonneg,mul_comm] using hh

lemma verticalFlow_inverse (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s z : ℝ) :
    verticalFlow ψ hψ (x+s) (-s) (verticalFlow ψ hψ x s z) = z := by
  have hq : (x+s,(intrinsicFlow ψ hψ (x,z) s).2) = intrinsicFlow ψ hψ (x,z) s :=
    Prod.ext (intrinsicFlow_fst ψ hψ (x,z) s).symm rfl
  unfold verticalFlow
  rw [hq,intrinsicFlow_inv]

lemma verticalFlow_hasDerivAt (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (x s z : ℝ) :
    HasDerivAt (verticalFlow ψ hψ x s) (verticalJacobian ψ hψ x s z) z := by
  have hh : ContDiff ℝ 1 (verticalFlow ψ hψ x s) := by
    unfold verticalFlow
    exact ((intrinsicFlow_contDiff ψ hψ (n := 0) hSmooth).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).snd
  exact ((hh.differentiable (by norm_num)) z).hasDerivAt

lemma verticalJacobian_nonneg (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s z : ℝ) : 0 ≤ verticalJacobian ψ hψ x s z :=
  (intrinsicFlow_vertical_strictMono ψ hψ x s).monotone.deriv_nonneg

lemma verticalJacobian_upper (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s z : ℝ) :
    verticalJacobian ψ hψ x s z ≤ Real.exp ((K : ℝ)*|s|) := by
  have hh := norm_deriv_le_of_lipschitz (x₀ := z) (verticalFlow_lipschitz ψ hψ x s)
  change ‖deriv (verticalFlow ψ hψ x s) z‖ ≤ Real.exp ((K : ℝ)*|s|) at hh
  rw [Real.norm_eq_abs] at hh
  unfold verticalJacobian
  exact (le_abs_self _).trans hh

/-- The actual inverse Jacobians have product one. -/
theorem verticalJacobian_inverse_product (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (x s z : ℝ) :
    verticalJacobian ψ hψ (x+s) (-s) (verticalFlow ψ hψ x s z)*
      verticalJacobian ψ hψ x s z = 1 := by
  have hinner := verticalFlow_hasDerivAt ψ hψ hSmooth x s z
  have houter := verticalFlow_hasDerivAt ψ hψ hSmooth (x+s) (-s) (verticalFlow ψ hψ x s z)
  have hid : HasDerivAt
      (fun w : ℝ => verticalFlow ψ hψ (x+s) (-s) (verticalFlow ψ hψ x s w)) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (verticalFlow_inverse ψ hψ x s))
  exact (houter.comp z hinner).unique hid

/-- Exact two-sided exponential bounds for the actual vertical Jacobian,
including negative characteristic times. -/
theorem verticalJacobian_bounds (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (x s z : ℝ) :
    Real.exp (-((K : ℝ)*|s|)) ≤ verticalJacobian ψ hψ x s z ∧
      verticalJacobian ψ hψ x s z ≤ Real.exp ((K : ℝ)*|s|) := by
  refine ⟨?_,verticalJacobian_upper ψ hψ x s z⟩
  have hp := verticalJacobian_inverse_product ψ hψ hSmooth x s z
  have hu := verticalJacobian_upper ψ hψ (x+s) (-s) (verticalFlow ψ hψ x s z)
  have hm := mul_le_mul_of_nonneg_right hu (verticalJacobian_nonneg ψ hψ x s z)
  rw [hp] at hm
  simp only [abs_neg] at hm
  have he : Real.exp ((K : ℝ)*|s|)*Real.exp (-((K : ℝ)*|s|)) = 1 := by
    rw [← Real.exp_add]
    simp
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((K : ℝ)*|s|))).mp
  nlinarith [he,hm]

/-- The source half-to-two Jacobian interval, discharged by an actual
small-time/Lipschitz inequality. -/
theorem verticalJacobian_small_time (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 1 ψ) (x s z : ℝ)
    (hsize : (K : ℝ)*|s| ≤ Real.log 2) :
    (1 : ℝ)/2 ≤ verticalJacobian ψ hψ x s z ∧ verticalJacobian ψ hψ x s z ≤ 2 := by
  have hh := verticalJacobian_bounds ψ hψ hSmooth x s z
  constructor
  · apply le_trans ?_ hh.1
    calc
      (1 : ℝ)/2 = Real.exp (-(Real.log 2)) := by
        rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ Real.exp (-((K : ℝ)*|s|)) := Real.exp_le_exp.mpr (neg_le_neg hsize)
  · apply hh.2.trans
    exact (Real.exp_le_exp.mpr hsize).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))

#print axioms verticalJacobian_inverse_product
#print axioms verticalJacobian_bounds
#print axioms verticalJacobian_small_time

end
end RicciVerification.L1Endpoint
