module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact scalar/inner-product estimates used by the source comparison
embedding F(s,θ)=(s,H(s)θ). The angle/chord and pi bounds reuse canonical
Mathlib kernel proofs; these estimates alone do not assert a global
Riemannian embedding or a path-distance comparison. -/
@[expose] public section
open InnerProductGeometry
set_option maxHeartbeats 300000

namespace RicciVerification.Comparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_angle_le_pi_half_chord (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ (Real.pi/2)*‖x-y‖ := by
  have ha := angle_nonneg x y
  have hc := Real.cos_le_one_sub_mul_cos_sq
    (show |angle x y| ≤ Real.pi by rw [abs_of_nonneg ha]; exact angle_le_pi x y)
  rw [cos_angle, hx, hy, one_mul, div_one] at hc
  have h := mul_le_mul_of_nonneg_left hc (sq_nonneg Real.pi)
  have he : Real.pi^2*(1-2/Real.pi^2*(angle x y)^2) = Real.pi^2-2*(angle x y)^2 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [he] at h
  have hn := norm_sub_pow_two_real x y
  rw [hx,hy] at hn
  have hn' := congrArg (fun t : ℝ => Real.pi^2*t) hn
  apply (sq_le_sq₀ ha (mul_nonneg (by positivity) (norm_nonneg _))).mp
  nlinarith only [h,hn']

theorem weighted_chord_identity (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (A B : ℝ) :
    ‖A • x-B • y‖^2 = (A-B)^2+A*B*‖x-y‖^2 := by
  simp only [norm_sub_pow_two_real, norm_smul, Real.norm_eq_abs, hx, hy, mul_one,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

theorem min_weight_mul_chord_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    min A B*‖x-y‖ ≤ ‖A • x-B • y‖ := by
  have hm : 0 ≤ min A B := le_min hA hB
  have hp : (min A B)^2 ≤ A*B := by
    rcases le_total A B with h | h
    · rw [min_eq_left h]
      nlinarith only [mul_nonneg hA (sub_nonneg.mpr h)]
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg hB (sub_nonneg.mpr h)]
  have hi := weighted_chord_identity x y hx hy A B
  apply (sq_le_sq₀ (mul_nonneg hm (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  have hmul := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x-y‖)
  nlinarith only [hi,hmul,sq_nonneg (A-B)]

theorem radial_angular_cauchy (s t c : ℝ) :
    (s+c*t)^2 ≤ (1+c^2)*(s^2+t^2) := by
  nlinarith only [sq_nonneg (t-c*s)]

/-- The source distortion bound uses a canonical, kernel-checked pi bound. -/
theorem embedding_constant_lt_three :
    Real.sqrt 2 * Real.sqrt (1+Real.pi^2/4) < 3 := by
  apply (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

end RicciVerification.Comparison
