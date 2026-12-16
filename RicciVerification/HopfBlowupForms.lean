module

public import RicciVerification.HopfBlowupPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Exact Hermitian products and connection form of the actual Hopf chart.
All derivatives below are the real Frechet derivative of the concrete map. -/
@[expose] public section
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section

 theorem inner_scale_sqrt {κ : ℝ} (hκ : 0 ≤ κ) (a b : ℂ) :
    inner ℂ ((Real.sqrt κ : ℂ)*a) ((Real.sqrt κ : ℂ)*b) =
      (κ : ℂ)*inner ℂ a b := by
  change inner ℂ ((Real.sqrt κ : ℂ) • a) ((Real.sqrt κ : ℂ) • b) = _
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal]
  have hs : (Real.sqrt κ : ℂ)^2 = (κ : ℂ) := by exact_mod_cast Real.sq_sqrt hκ
  calc
    _ = (Real.sqrt κ : ℂ)^2 * inner ℂ a b := by ring
    _ = _ := by rw [hs]

 theorem inner_affine_horizontal {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    inner ℂ (affineVector κ w) (horizontalLift κ v) = (κ : ℂ)*inner ℂ w v := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [affineVector_zero, horizontalLift_zero, inner_zero_right, zero_add,
    affineVector_succ, horizontalLift_succ]
  simp_rw [inner_scale_sqrt hκ]
  rw [← Finset.mul_sum, ← PiLp.inner_apply]

 theorem inner_horizontal_horizontal {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    inner ℂ (horizontalLift κ w) (horizontalLift κ v) = (κ : ℂ)*inner ℂ w v := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [horizontalLift_zero, inner_zero_left, zero_add, horizontalLift_succ]
  simp_rw [inner_scale_sqrt hκ]
  rw [← Finset.mul_sum, ← PiLp.inner_apply]

 theorem inner_affine_self {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    inner ℂ (affineVector κ w) (affineVector κ w) = ((denominator κ w)^2 : ℝ) := by
  rw [inner_self_eq_norm_sq_to_K, norm_affineVector hκ]
  norm_cast

 theorem inner_phase_smul {m : ℕ} (κ z0 : ℝ) (u v : Compact.HopfAmbient m) :
    inner ℂ (phase κ z0 • u) (phase κ z0 • v) = inner ℂ u v := by
  rw [inner_smul_left, inner_smul_right]
  have hc : (starRingEnd ℂ) (phase κ z0) * phase κ z0 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
    norm_num
  calc
    _ = ((starRingEnd ℂ) (phase κ z0)*phase κ z0)*inner ℂ u v := by ring
    _ = _ := by rw [hc, one_mul]

 theorem norm_normalizedAffine {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    ‖normalizedAffine κ w‖ = 1 := by
  rw [normalizedAffine, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (denominator_pos hκ w)), norm_affineVector hκ]
  exact inv_mul_cancel₀ (denominator_pos hκ w).ne'

 theorem inner_real_smul_left {m : ℕ} (r : ℝ) (u v : Compact.HopfAmbient m) :
    inner ℂ (r • u) v = (r : ℂ)*inner ℂ u v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, Complex.real_smul]

 theorem inner_real_smul_right {m : ℕ} (r : ℝ) (u v : Compact.HopfAmbient m) :
    inner ℂ u (r • v) = (r : ℂ)*inner ℂ u v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right, Complex.real_smul]

 theorem im_inner_normalizedAffine_differential {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    (inner ℂ (normalizedAffine κ w) (fderiv ℝ (normalizedAffine κ) w v)).im =
      κ * (inner ℂ w v).im / (denominator κ w)^2 := by
  rw [normalizedAffine_fderiv_apply hκ, normalizedAffine, inner_sub_right]
  rw [inner_real_smul_left, inner_real_smul_right, inner_real_smul_right, inner_real_smul_left]
  rw [inner_affine_horizontal hκ, inner_affine_self hκ]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  field_simp [(denominator_pos hκ w).ne']
  <;> ring

/-- The pullback Hopf form has exactly the source's circle normalization. -/
 theorem im_inner_ambientMap_differential {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Coordinates m) :
    (inner ℂ (ambientMap κ q) (fderiv ℝ (ambientMap κ) q v)).im =
      2*κ*v.2 + κ*(inner ℂ q.1 v.1).im/(denominator κ q.1)^2 := by
  rw [ambientMap_fderiv_apply hκ, inner_add_right]
  have hpart : inner ℂ (ambientMap κ q)
      (phase κ q.2 • ((denominator κ q.1)⁻¹ • horizontalLift κ v.1 -
        (κ * inner ℝ q.1 v.1 / (denominator κ q.1)^3) • affineVector κ q.1)) =
      inner ℂ (normalizedAffine κ q.1) (fderiv ℝ (normalizedAffine κ) q.1 v.1) := by
    rw [normalizedAffine_fderiv_apply hκ]
    exact inner_phase_smul κ q.2 _ _
  rw [hpart, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_ambientMap hκ]
  simp only [one_pow, Complex.ofReal_one, mul_one, Complex.add_im,
    im_inner_normalizedAffine_differential hκ, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
  norm_num
  <;> ring

#print axioms inner_affine_horizontal
#print axioms im_inner_ambientMap_differential

end
end RicciVerification.HopfBlowup
