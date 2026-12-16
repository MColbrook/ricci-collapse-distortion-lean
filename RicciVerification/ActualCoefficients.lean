module

public import RicciVerification.WarpAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The exact derivative expressions required by the geometric Ricci formula.
Every derivative below is taken from the paper's actual functions. These
are scalar identities; this module does not define a Ricci tensor.
-/

@[expose] public section

namespace RicciVerification
noncomputable section

def radialDerivativeExpression (m p r : ℝ) : ℝ :=
  -p * (deriv (deriv paperF) r / paperF r) -
    2 * m * (deriv (deriv paperA) r / paperA r) - deriv (deriv paperB) r / paperB r

def horizontalDerivativeExpression (m p r : ℝ) : ℝ :=
  -(deriv (deriv paperA) r / paperA r) + (deriv paperA r / paperA r) ^ 2 -
    (p * (deriv paperF r / paperF r) +
      2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
      (deriv paperA r / paperA r) - (paperB r / (paperA r) ^ 2) ^ 2 / 2

def centralDerivativeExpression (m p r : ℝ) : ℝ :=
  -(deriv (deriv paperB) r / paperB r) + (deriv paperB r / paperB r) ^ 2 -
    (p * (deriv paperF r / paperF r) +
      2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
      (deriv paperB r / paperB r) + m * (paperB r / (paperA r) ^ 2) ^ 2 / 2

def sphericalDerivativeExpression (m p r : ℝ) : ℝ :=
  (p - 1) * (1 - (deriv paperF r) ^ 2) / (paperF r) ^ 2 -
    deriv (deriv paperF) r / paperF r -
    (2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
      (deriv paperF r / paperF r)

theorem paper_actual_horizontal_identity {r : ℝ} (hr : r ≠ 0) (m p : ℝ) :
    paperU r *
      (-(deriv (deriv paperA) r / paperA r) + (deriv paperA r / paperA r) ^ 2 -
        (p * (deriv paperF r / paperF r) +
          2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
          (deriv paperA r / paperA r) - (paperB r / (paperA r) ^ 2) ^ 2 / 2) =
      groupExpr p (aCoeff m (paperL r)) (qCoeff (paperL r))
        (dqCoeff (paperL r)) (paperV r) - qCoeff (paperL r) / 2 := by
  have ha2 : deriv (deriv paperA) r / paperA r =
      (-qCoeff (paperL r) +
        (2 * qCoeff (paperL r) + (qCoeff (paperL r)) ^ 2 + dqCoeff (paperL r)) *
          paperV r) / paperU r := by
    apply (eq_div_iff (paperU_pos r).ne').mpr
    simpa only [mul_comm] using paperA_secondDeriv_ratio r
  rw [ha2, paperA_deriv_ratio, paperB_deriv_ratio, paperF_deriv_ratio hr,
    paper_structure_square]
  simp only [groupExpr, aCoeff, dqCoeff, qCoeff, hCoeff, paperV, paperEta]
  field_simp [hr, (paperU_pos r).ne', (paperL_pos r).ne']
  ring

theorem paper_actual_central_identity {r : ℝ} (hr : r ≠ 0) (m p : ℝ) :
    paperU r *
      (-(deriv (deriv paperB) r / paperB r) + (deriv paperB r / paperB r) ^ 2 -
        (p * (deriv paperF r / paperF r) +
          2 * m * (deriv paperA r / paperA r) + deriv paperB r / paperB r) *
          (deriv paperB r / paperB r) + m * (paperB r / (paperA r) ^ 2) ^ 2 / 2) =
      groupExpr p (aCoeff m (paperL r)) (hCoeff (paperL r))
        (dhCoeff (paperL r)) (paperV r) + m * qCoeff (paperL r) / 2 := by
  have hb2 : deriv (deriv paperB) r / paperB r =
      (-hCoeff (paperL r) +
        (2 * hCoeff (paperL r) + (hCoeff (paperL r)) ^ 2 + dhCoeff (paperL r)) *
          paperV r) / paperU r := by
    apply (eq_div_iff (paperU_pos r).ne').mpr
    simpa only [mul_comm] using paperB_secondDeriv_ratio r
  rw [hb2, paperA_deriv_ratio, paperB_deriv_ratio, paperF_deriv_ratio hr,
    paper_structure_square]
  simp only [groupExpr, aCoeff, dhCoeff, qCoeff, hCoeff, paperV, paperEta]
  field_simp [hr, (paperU_pos r).ne', (paperL_pos r).ne']
  ring

theorem horizontalDerivativeExpression_scaled_lower {r m p : ℝ}
    (hr : r ≠ 0) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    39 / (80 * paperL r) ≤ paperU r * horizontalDerivativeExpression m p r := by
  rw [horizontalDerivativeExpression, paper_actual_horizontal_identity hr]
  obtain ⟨hA0, hA⟩ := aCoeff_bounds hm0 hm2 (paperL_ge_hundred r)
  have hl := groupExpr_lower hp hA0 hA (qCoeff_bounds (paperL_ge_hundred r)).1.le
    (dqCoeff_bounds (paperL_ge_hundred r)).1 (dqCoeff_relative (paperL_ge_hundred r))
    (paperV_nonneg r) (paperV_lt_one r).le
  have heq : (39 / (80 * paperL r) : ℝ) = (39 / 20) * qCoeff (paperL r) := by
    unfold qCoeff
    field_simp [(paperL_pos r).ne']
    norm_num
  rw [heq]
  linarith

theorem centralDerivativeExpression_scaled_lower {r m p : ℝ}
    (hr : r ≠ 0) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    (49 / 20 : ℝ) ≤ paperU r * centralDerivativeExpression m p r := by
  rw [centralDerivativeExpression, paper_actual_central_identity hr]
  obtain ⟨hA0, hA⟩ := aCoeff_bounds hm0 hm2 (paperL_ge_hundred r)
  have hh1 := (hCoeff_bounds (paperL_ge_hundred r)).1
  have hl := groupExpr_lower hp hA0 hA (show 0 ≤ hCoeff (paperL r) by linarith)
    (dhCoeff_bounds (paperL_ge_hundred r)).1 (dhCoeff_relative (paperL_ge_hundred r))
    (paperV_nonneg r) (paperV_lt_one r).le
  have hmq := mul_nonneg hm0 (qCoeff_bounds (paperL_ge_hundred r)).1.le
  linarith

/-- A positive continuous scale for later extension across the polar axis.
It bounds derivative expressions here, with no geometric identification. -/
def derivativeMargin (r : ℝ) : ℝ := 1 / (10 * paperU r * paperL r)

theorem derivativeMargin_pos (r : ℝ) : 0 < derivativeMargin r := by
  have hU := paperU_pos r
  have hL := paperL_pos r
  unfold derivativeMargin
  positivity

theorem derivativeMargin_scaled (r : ℝ) :
    paperU r * derivativeMargin r = 1 / (10 * paperL r) := by
  unfold derivativeMargin
  field_simp [(paperU_pos r).ne', (paperL_pos r).ne']

theorem derivativeMargin_le_of_scaled {r E : ℝ}
    (h : 1 / (10 * paperL r) ≤ paperU r * E) : derivativeMargin r ≤ E := by
  apply le_of_mul_le_mul_left (a := paperU r) ?_ (paperU_pos r)
  rwa [derivativeMargin_scaled]

theorem derivativeExpressions_uniform_lower {r m p : ℝ}
    (hr : 0 < r) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    derivativeMargin r ≤ radialDerivativeExpression m p r ∧
    derivativeMargin r ≤ horizontalDerivativeExpression m p r ∧
    derivativeMargin r ≤ centralDerivativeExpression m p r ∧
    derivativeMargin r ≤ sphericalDerivativeExpression m p r := by
  have hL := paperL_ge_hundred r
  have hLp := paperL_pos r
  have hs : (1 / (10 * paperL r) : ℝ) ≤ 1 / 1000 := by
    apply (div_le_iff₀ (show 0 < 10 * paperL r by positivity)).mpr
    nlinarith
  constructor
  · apply derivativeMargin_le_of_scaled
    have hrad := paper_actual_radial_margin hr.ne' hm0 hm2 hp
    change (777 / 4000 : ℝ) ≤ paperU r * radialDerivativeExpression m p r at hrad
    linarith
  constructor
  · apply derivativeMargin_le_of_scaled
    have hhor := horizontalDerivativeExpression_scaled_lower hr.ne' hm0 hm2 hp
    have hc : (1 / (10 * paperL r) : ℝ) ≤ 39 / (80 * paperL r) := by
      apply (div_le_div_iff₀ (show 0 < 10 * paperL r by positivity)
        (show 0 < 80 * paperL r by positivity)).mpr
      nlinarith
    exact hc.trans hhor
  constructor
  · apply derivativeMargin_le_of_scaled
    have hcen := centralDerivativeExpression_scaled_lower hr.ne' hm0 hm2 hp
    linarith
  · apply derivativeMargin_le_of_scaled
    have hsph := paper_actual_spherical_margin hr hm0 (show 1 ≤ p by linarith)
    change 1 / (4 * paperU r) ≤ sphericalDerivativeExpression m p r at hsph
    have hb := mul_le_mul_of_nonneg_left hsph (paperU_pos r).le
    have heq : paperU r * (1 / (4 * paperU r)) = (1 / 4 : ℝ) := by
      field_simp [(paperU_pos r).ne']
    rw [heq] at hb
    linarith

end
end RicciVerification
