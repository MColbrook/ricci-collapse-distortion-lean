module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Chord control for the genuine round angle. The proof reuses Mathlib's
Jordan cosine inequality and inner-product norm identity. Normalization
is estimated in the original inner-product space, without replacing an
intrinsic distance by an assigned chord distance. -/
@[expose] public section
open InnerProductGeometry NormedSpace
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Geometry
noncomputable section

 theorem angle_le_pi_half_chord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    angle x y≤(Real.pi/2)*‖x-y‖ := by
  have ha := angle_nonneg x y
  have hb := angle_le_pi x y
  have hc := Real.cos_le_one_sub_mul_cos_sq
    (show |angle x y|≤Real.pi by rwa [abs_of_nonneg ha])
  have he : ‖x-y‖^2=2-2*Real.cos (angle x y) := by
    rw [norm_sub_pow_two_real,hx,hy,inner_eq_cos_angle_of_norm_eq_one hx hy]
    ring
  have hp := Real.pi_pos
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg Real.pi)
  have hid : Real.pi^2*(1-2/Real.pi^2*angle x y^2)=
      Real.pi^2-2*angle x y^2 := by field_simp [Real.pi_ne_zero]
  rw [hid] at hc'
  have hn := norm_nonneg (x-y)
  have he' := congrArg (fun z : ℝ => Real.pi^2*z) he
  apply (sq_le_sq₀ ha (mul_nonneg (by positivity : 0≤Real.pi/2) hn)).mp
  nlinarith only [hc',he']

 theorem normalized_chord_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (hx : x≠0) :
    ‖y‖*‖normalize x-normalize y‖≤‖x-y‖+|‖x‖-‖y‖| := by
  calc
    _ = ‖‖y‖ • (normalize x-normalize y)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y)]
    _ = ‖(‖y‖-‖x‖) • normalize x+(x-y)‖ := by
      congr 1
      rw [smul_sub,sub_smul,norm_smul_normalize,norm_smul_normalize]
      abel
    _ ≤ ‖(‖y‖-‖x‖) • normalize x‖+‖x-y‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul,norm_normalize hx,Real.norm_eq_abs,mul_one,abs_sub_comm]
      ring

#print axioms angle_le_pi_half_chord
#print axioms normalized_chord_mul_norm_le
end
end RicciVerification.Geometry
