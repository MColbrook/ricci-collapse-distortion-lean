module

public import RicciVerification.SecondDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact identities and bounds for the actual warping functions. The
curvature-shaped expressions here are scalar combinations of actual
derivatives. Their geometric identification remains a separate proof. -/

@[expose] public section

namespace RicciVerification
noncomputable section

theorem paperA_fourth_power (r : ℝ) :
    (paperA r) ^ 4 = paperL r ^ (-(1 : ℝ) / 2) := by
  unfold paperA
  rw [← Real.rpow_mul_natCast (paperL_pos r).le]
  congr 1
  norm_num

theorem paperB_square (r : ℝ) :
    (paperB r) ^ 2 = (1 / 4 : ℝ) * (paperU r)⁻¹ *
      paperL r ^ (-(3 : ℝ) / 2) := by
  have hU : (paperU r ^ (-(1 : ℝ) / 2)) ^ 2 = (paperU r)⁻¹ := by
    rw [← Real.rpow_mul_natCast (paperU_pos r).le]
    norm_num [Real.rpow_neg_one]
  have hL : (paperL r ^ (-(3 : ℝ) / 4)) ^ 2 =
      paperL r ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast (paperL_pos r).le]
    congr 1
    norm_num [Real.rpow_neg_one]
  simp only [paperB, mul_pow, hU, hL]
  ring

/-- The structure coefficient computed from the exact two source warps. -/
theorem paper_structure_square (r : ℝ) :
    (paperB r / (paperA r) ^ 2) ^ 2 = 1 / (4 * paperU r * paperL r) := by
  have hL : paperL r ^ (-(3 : ℝ) / 2) / paperL r ^ (-(1 : ℝ) / 2) =
      (paperL r)⁻¹ := by
    rw [← Real.rpow_sub (paperL_pos r)]
    norm_num [Real.rpow_neg_one]
  rw [div_pow, ← pow_mul, show 2 * 2 = 4 from rfl, paperA_fourth_power, paperB_square]
  calc
    _ = ((1 / 4 : ℝ) * (paperU r)⁻¹) *
        (paperL r ^ (-(3 : ℝ) / 2) / paperL r ^ (-(1 : ℝ) / 2)) := by ring
    _ = _ := by
      rw [hL]
      field_simp [(paperU_pos r).ne', (paperL_pos r).ne']

theorem paper_scaled_structure_square (r : ℝ) :
    paperU r * (paperB r / (paperA r) ^ 2) ^ 2 = qCoeff (paperL r) := by
  rw [paper_structure_square]
  unfold qCoeff
  field_simp [(paperU_pos r).ne', (paperL_pos r).ne']

theorem paperF_deriv_bounds (r : ℝ) : 0 < deriv paperF r ∧ deriv paperF r ≤ 1 := by
  have hU : 1 ≤ paperU r := by unfold paperU; nlinarith [sq_nonneg r]
  have hpow : 0 < paperU r ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos (paperU_pos r) _
  have hpow1 : paperU r ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
  have hv0 := paperV_nonneg r
  have hv1 := paperV_lt_one r
  rw [(paperF_hasDerivAt r).deriv]
  constructor
  · exact mul_pos hpow (by linarith)
  · calc
      _ ≤ 1 * 1 := mul_le_mul hpow1 (by linarith) (by linarith) (by norm_num)
      _ = 1 := by ring

theorem paper_group_logDerivative_nonpos {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) :
    2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r ≤ 0 := by
  have hL := paperL_pos r
  have heta : 0 ≤ paperEta r := div_nonneg hr (paperU_pos r).le
  have hq : 0 ≤ 1 / (4 * paperL r) := by positivity
  have hh : 0 ≤ 1 + 3 / (2 * paperL r) := by positivity
  rw [paperA_deriv_ratio, paperB_deriv_ratio]
  have hma : 0 ≤ 2 * m * (1 / (4 * paperL r)) * paperEta r := by positivity
  have hb : 0 ≤ (1 + 3 / (2 * paperL r)) * paperEta r := by positivity
  nlinarith

/-- Positive bound for the actual scalar spherical derivative expression.
The geometric warped-product Ricci formula is a separate obligation. -/
theorem paper_actual_spherical_margin {r m p : ℝ}
    (hr : 0 < r) (hm : 0 ≤ m) (hp : 1 ≤ p) :
    1 / (4 * paperU r) ≤
      (p - 1) * (1 - (deriv paperF r) ^ 2) / (paperF r) ^ 2 -
        deriv (deriv paperF) r / paperF r -
        (2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
          (deriv paperF r / paperF r) := by
  have hf := paperF_pos hr
  obtain ⟨hfp, hfp1⟩ := paperF_deriv_bounds r
  have hfpsq : (deriv paperF r) ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul hfp1 hfp1 hfp.le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hsec : 0 ≤ (p - 1) * (1 - (deriv paperF r) ^ 2) / (paperF r) ^ 2 := by
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hcross : 0 ≤
      -(2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
        (deriv paperF r / paperF r) :=
    mul_nonneg (neg_nonneg.mpr (paper_group_logDerivative_nonpos hr.le hm))
      (div_nonneg hfp.le hf.le)
  have hff : (1 / 4 : ℝ) ≤ paperU r *
      (-(deriv (deriv paperF) r) / paperF r) := by
    rw [paperF_secondDeriv_ratio hr.ne']
    linarith [paperV_lt_one r]
  have hsecond : (1 / 4 : ℝ) / paperU r ≤
      -(deriv (deriv paperF) r) / paperF r := by
    apply (div_le_iff₀ (paperU_pos r)).mpr
    nlinarith
  have hfrac : (1 / (4 * paperU r) : ℝ) = (1 / 4 : ℝ) / paperU r := by ring
  rw [hfrac]
  rw [neg_div] at hsecond
  rw [neg_mul] at hcross
  linarith only [hsecond, hsec, hcross]

end
end RicciVerification
