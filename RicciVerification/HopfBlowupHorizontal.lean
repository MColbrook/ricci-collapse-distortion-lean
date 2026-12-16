module

public import RicciVerification.HopfBlowupForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Actual horizontal quadratic form of the source Hopf chart. -/
@[expose] public section
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section

 theorem real_inner_affine_horizontal {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    inner ℝ (affineVector κ w) (horizontalLift κ v) = κ*inner ℝ w v := by
  rw [EuclideanSpace.real_inner_eq_re_inner, inner_affine_horizontal hκ]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [EuclideanSpace.real_inner_eq_re_inner]

 theorem real_inner_horizontal_horizontal {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    inner ℝ (horizontalLift κ w) (horizontalLift κ v) = κ*inner ℝ w v := by
  rw [EuclideanSpace.real_inner_eq_re_inner, inner_horizontal_horizontal hκ]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [EuclideanSpace.real_inner_eq_re_inner]

 theorem real_inner_affine_self {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    inner ℝ (affineVector κ w) (affineVector κ w) = (denominator κ w)^2 := by
  rw [real_inner_self_eq_norm_sq, norm_affineVector hκ]

 theorem normalizedAffine_differential_norm_sq {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    ‖fderiv ℝ (normalizedAffine κ) w v‖^2 =
      κ*‖v‖^2/(denominator κ w)^2 -
      κ^2*(inner ℝ w v)^2/(denominator κ w)^4 := by
  rw [← real_inner_self_eq_norm_sq, normalizedAffine_fderiv_apply hκ]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_horizontal_horizontal hκ, real_inner_affine_horizontal hκ,
    real_inner_comm (affineVector κ w) (horizontalLift κ v), real_inner_affine_horizontal hκ,
    real_inner_affine_self hκ, real_inner_self_eq_norm_sq]
  field_simp [(denominator_pos hκ w).ne']
  <;> ring

 theorem real_inner_I_left {m : ℕ} (u v : Compact.HopfAmbient m) :
    inner ℝ (Complex.I • u) v = (inner ℂ u v).im := by
  rw [EuclideanSpace.real_inner_eq_re_inner, inner_smul_left]
  simp

 theorem differential_factor {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q v : Coordinates m) :
    fderiv ℝ (ambientMap κ) q v = phase κ q.2 •
      (fderiv ℝ (normalizedAffine κ) q.1 v.1 +
        (((2*κ*v.2 : ℝ) : ℂ)*Complex.I) • normalizedAffine κ q.1) := by
  rw [ambientMap_fderiv_apply hκ, normalizedAffine_fderiv_apply hκ, smul_add]
  congr 1
  rw [ambientMap, smul_smul, smul_smul]
  congr 1
  ring

 theorem ambientMap_differential_norm_sq {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Coordinates m) :
    ‖fderiv ℝ (ambientMap κ) q v‖^2 =
      ‖fderiv ℝ (normalizedAffine κ) q.1 v.1‖^2 +
      2*(2*κ*v.2)*(κ*(inner ℂ q.1 v.1).im/(denominator κ q.1)^2) + (2*κ*v.2)^2 := by
  have hscalar : (((2*κ*v.2 : ℝ) : ℂ)*Complex.I) • normalizedAffine κ q.1 =
      (2*κ*v.2) • (Complex.I • normalizedAffine κ q.1) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rfl
  have hn : ‖(((2*κ*v.2 : ℝ) : ℂ)*Complex.I) • normalizedAffine κ q.1‖^2 = (2*κ*v.2)^2 := by
    rw [hscalar, norm_smul, norm_smul, Complex.norm_I, one_mul, norm_normalizedAffine hκ,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ (fderiv ℝ (normalizedAffine κ) q.1 v.1)
      ((((2*κ*v.2 : ℝ) : ℂ)*Complex.I) • normalizedAffine κ q.1) =
      (2*κ*v.2)*(κ*(inner ℂ q.1 v.1).im/(denominator κ q.1)^2) := by
    rw [hscalar, real_inner_smul_right,
      real_inner_comm (Complex.I • normalizedAffine κ q.1)
        (fderiv ℝ (normalizedAffine κ) q.1 v.1),
      real_inner_I_left, im_inner_normalizedAffine_differential hκ]
  rw [differential_factor hκ, norm_smul, norm_phase, one_mul, norm_add_sq_real, hn, hi]
  ring

/-- The actual round-horizontal pullback quadratic form, before dividing
by kappa, is independent of the symmetric central coordinate derivative. -/
 theorem ambientMap_horizontal_norm_sq {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Coordinates m) :
    ‖fderiv ℝ (ambientMap κ) q v‖^2 -
      (inner ℂ (ambientMap κ q) (fderiv ℝ (ambientMap κ) q v)).im^2 =
      κ*‖v.1‖^2/(denominator κ q.1)^2 -
        κ^2*‖inner ℂ q.1 v.1‖^2/(denominator κ q.1)^4 := by
  rw [ambientMap_differential_norm_sq hκ, im_inner_ambientMap_differential hκ,
    normalizedAffine_differential_norm_sq hκ, EuclideanSpace.real_inner_eq_re_inner,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp [(denominator_pos hκ q.1).ne']
  <;> ring

/-- Exactly the source Fubini--Study tensor formula in the affine chart,
now derived from the genuine Frechet differential of the sphere map. -/
 theorem horizontal_pullback_source {m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q v : Coordinates m) :
    (‖fderiv ℝ (ambientMap κ) q v‖^2 -
      (inner ℂ (ambientMap κ q) (fderiv ℝ (ambientMap κ) q v)).im^2) / κ =
      ‖v.1‖^2/(1+κ*‖q.1‖^2) - κ*‖inner ℂ q.1 v.1‖^2/(1+κ*‖q.1‖^2)^2 := by
  have hD : (denominator κ q.1)^2 = 1+κ*‖q.1‖^2 :=
    Real.sq_sqrt (by positivity)
  have hD4 : (denominator κ q.1)^4 = (1+κ*‖q.1‖^2)^2 := by
    calc
      _ = ((denominator κ q.1)^2)^2 := by ring
      _ = _ := by rw [hD]
  rw [ambientMap_horizontal_norm_sq hκ.le, hD4, hD]
  field_simp [hκ.ne', show 1+κ*‖q.1‖^2 ≠ 0 by positivity]
  <;> ring

#print axioms ambientMap_horizontal_norm_sq
#print axioms horizontal_pullback_source

#print axioms normalizedAffine_differential_norm_sq
#print axioms differential_factor

end
end RicciVerification.HopfBlowup
