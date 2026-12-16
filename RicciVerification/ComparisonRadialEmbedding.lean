module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Genuine smooth radial contraction x↦(1+‖x‖²)^(-1/4)x and its actual
Fréchet derivative. Its derivative decreases the Euclidean quadratic form
by the exact factor (1+‖x‖²)^(-1/2), used by the comparison latitude map. -/
@[expose] public section
open scoped ContDiff
set_option maxHeartbeats 500000

namespace RicciVerification.Comparison
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialU (x : E) : ℝ := 1+‖x‖^2

theorem radialU_pos (x : E) : 0 < radialU x := by
  unfold radialU
  positivity

def radialContraction (x : E) : E := (radialU x)^(-(1 : ℝ)/4) • x

def radialContractionDerivative (x : E) : E →L[ℝ] E :=
  (radialU x)^(-(1 : ℝ)/4) •
    (ContinuousLinearMap.id ℝ E - ((1/(2*radialU x)) • innerSL ℝ x).smulRight x)

theorem radialContractionDerivative_apply (x v : E) :
    radialContractionDerivative x v = (radialU x)^(-(1 : ℝ)/4) •
      (v - ((1/(2*radialU x))*inner ℝ x v) • x) := by
  simp [radialContractionDerivative, ContinuousLinearMap.smulRight_apply]

theorem radialContraction_contDiff : ContDiff ℝ ∞ (@radialContraction E _ _) := by
  have hU : ContDiff ℝ ∞ (radialU (E := E)) :=
    contDiff_const.add ((contDiff_id : ContDiff ℝ ∞ (fun x : E => x)).norm_sq (𝕜 := ℝ))
  exact (hU.rpow_const_of_ne (fun x => (radialU_pos x).ne')).smul contDiff_id

theorem radialContraction_hasFDerivAt (x : E) :
    HasFDerivAt radialContraction (radialContractionDerivative x) x := by
  have hU : HasFDerivAt (radialU (E := E)) (2 • innerSL ℝ x) x := by
    change HasFDerivAt (fun y : E => 1+‖y‖^2) (2 • innerSL ℝ x) x
    apply ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).congr_fderiv
    ext v
    simp
  have hc := hU.rpow_const (p := -(1 : ℝ)/4) (Or.inl (radialU_pos x).ne')
  have h := hc.smul (hasFDerivAt_id x)
  have hraw : HasFDerivAt radialContraction
      ((radialU x)^(-(1 : ℝ)/4) • ContinuousLinearMap.id ℝ E +
        ((-(1 : ℝ)/4*(radialU x)^(-(1 : ℝ)/4-1)) • 2 • innerSL ℝ x).smulRight x) x := by
    change HasFDerivAt (fun y : E => (radialU y)^(-(1 : ℝ)/4) • y) _ x
    change HasFDerivAt (fun y : E => (radialU y)^(-(1 : ℝ)/4) • y) _ x at h
    exact h
  apply hraw.congr_fderiv
  rw [Real.rpow_sub (radialU_pos x), Real.rpow_one]
  ext v
  simp [radialContractionDerivative, div_eq_mul_inv, mul_inv_rev]
  module

/-- The non-radial part has full weight and the radial derivative contracts. -/
theorem radialContractionDerivative_norm_sq_le (x v : E) :
    ‖radialContractionDerivative x v‖^2 ≤ (radialU x)^(-(1 : ℝ)/2)*‖v‖^2 := by
  have hUpos := radialU_pos x
  let t : ℝ := 1/(2*radialU x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htn : t*‖x‖^2 ≤ 2 := by
    dsimp [t]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*radialU x)).mpr
    unfold radialU
    nlinarith [sq_nonneg ‖x‖]
  have hcoef : 0 ≤ 2*t-t^2*‖x‖^2 := by
    have h := mul_le_mul_of_nonneg_left htn ht
    nlinarith only [h]
  have hterm := mul_nonneg hcoef (sq_nonneg (inner ℝ x v))
  have hnorm : ‖v-(t*inner ℝ x v) • x‖^2 ≤ ‖v‖^2 := by
    rw [norm_sub_pow_two_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm x v]
    nlinarith only [hterm]
  have hp : ((radialU x)^(-(1 : ℝ)/4))^2 = (radialU x)^(-(1 : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast (radialU_pos x).le]
    congr 1
    norm_num
  rw [radialContractionDerivative_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hp]
  exact mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (radialU_pos x).le _)

end
end RicciVerification.Comparison
