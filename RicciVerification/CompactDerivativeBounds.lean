module

public import RicciVerification.CompactCoefficientBounds
public import RicciVerification.ActualCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual derivatives of the capped vertical warp `b+κ` in Proposition 5.1.
Every expression uses `deriv` of the original functions. These scalar inputs
are separate from the actual geometric curvature identification. Calculus
and proof-producing algebra are reused from pinned Mathlib, Apache-2.0. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Compact
noncomputable section

def cappedB (S r : ℝ) : ℝ := paperB r + κ S

theorem cappedB_pos {S : ℝ} (hS : 0 < S) (r : ℝ) : 0 < cappedB S r :=
  add_pos (paperB_pos r) (κ_pos hS)

theorem cappedB_hasDerivAt (S r : ℝ) :
    HasDerivAt (cappedB S) (deriv paperB r) r := by
  convert (paperB_hasDerivAt r).add_const (κ S) using 1
  · funext t
    rfl
  · exact (paperB_hasDerivAt r).deriv

theorem cappedB_deriv (S r : ℝ) : deriv (cappedB S) r = deriv paperB r :=
  (cappedB_hasDerivAt S r).deriv

theorem cappedB_secondDeriv (S r : ℝ) :
    deriv (deriv (cappedB S)) r = deriv (deriv paperB) r := by
  rw [show deriv (cappedB S) = deriv paperB from funext (cappedB_deriv S)]

theorem cappedB_deriv_ratio {S : ℝ} (hS : 0 < S) (r : ℝ) :
    deriv (cappedB S) r / cappedB S r = capTau S r * (deriv paperB r / paperB r) := by
  rw [cappedB_deriv]
  unfold cappedB capTau
  field_simp [(paperB_pos r).ne', (cappedB_pos hS r).ne']

theorem cappedB_secondDeriv_ratio {S : ℝ} (hS : 0 < S) (r : ℝ) :
    deriv (deriv (cappedB S)) r / cappedB S r =
      capTau S r * (deriv (deriv paperB) r / paperB r) := by
  rw [cappedB_secondDeriv]
  unfold cappedB capTau
  field_simp [(paperB_pos r).ne', (cappedB_pos hS r).ne']

def cappedRadialDerivativeExpression (m p S r : ℝ) : ℝ :=
  -p * (deriv (deriv paperF) r / paperF r) -
    2 * m * (deriv (deriv paperA) r / paperA r) -
      deriv (deriv (cappedB S)) r / cappedB S r

theorem cappedRadialDerivativeExpression_scaled {S r : ℝ} (hS : 0 < S)
    (hr : r ≠ 0) (m p : ℝ) :
    paperU r * cappedRadialDerivativeExpression m p S r =
      p * (3 / 2 - 5 * paperV r / 4) +
      2 * m * (qCoeff (paperL r) -
        (2 * qCoeff (paperL r) + (qCoeff (paperL r))^2 + dqCoeff (paperL r)) * paperV r) +
      capTau S r * (hCoeff (paperL r) -
        (2 * hCoeff (paperL r) + (hCoeff (paperL r))^2 + dhCoeff (paperL r)) * paperV r) := by
  have hf : paperU r * (-(deriv (deriv paperF) r / paperF r)) =
      3 / 2 - 5 * paperV r / 4 := by
    simpa only [neg_div] using paperF_secondDeriv_ratio hr
  unfold cappedRadialDerivativeExpression
  rw [cappedB_secondDeriv_ratio hS]
  calc
    _ = p * (paperU r * (-(deriv (deriv paperF) r / paperF r))) -
        2 * m * (paperU r * (deriv (deriv paperA) r / paperA r)) -
        capTau S r * (paperU r * (deriv (deriv paperB) r / paperB r)) := by ring
    _ = _ := by rw [hf, paperA_secondDeriv_ratio, paperB_secondDeriv_ratio]; ring

theorem cappedRadialDerivativeExpression_margin {S r m p : ℝ} (hS : 0 < S)
    (hr : r ≠ 0) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    777 / 4000 ≤ paperU r * cappedRadialDerivativeExpression m p S r := by
  rw [cappedRadialDerivativeExpression_scaled hS hr]
  exact capped_radial_margin hm0 hm2 hp (paperL_ge_hundred r)
    (paperV_nonneg r) (paperV_lt_one r).le (capTau_bounds hS r).1 (capTau_bounds hS r).2

def cappedMeanCurvature (m p S r : ℝ) : ℝ :=
  p * (deriv paperF r / paperF r) + 2 * m * (deriv paperA r / paperA r) +
    deriv (cappedB S) r / cappedB S r

theorem cappedMeanCurvature_scaled {S r : ℝ} (hS : 0 < S)
    (hr : r ≠ 0) (m p : ℝ) :
    r * cappedMeanCurvature m p S r = p * (1 - paperV r / 2) -
      (2 * m * qCoeff (paperL r) + capTau S r * hCoeff (paperL r)) * paperV r := by
  rw [cappedMeanCurvature, cappedB_deriv_ratio hS, paperF_deriv_ratio hr,
    paperA_deriv_ratio, paperB_deriv_ratio]
  unfold paperV paperEta qCoeff hCoeff
  field_simp [hr, (paperU_pos r).ne', (paperL_pos r).ne']
  ring

theorem cappedMeanCurvature_scaled_lower {S r m p : ℝ} (hS : 0 < S)
    (hr : r ≠ 0) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    p / 2 - 41 / 40 ≤ r * cappedMeanCurvature m p S r := by
  rw [cappedMeanCurvature_scaled hS hr]
  exact capped_scaled_mean_curvature_lower hm0 hm2 hp (paperL_ge_hundred r)
    (paperV_nonneg r) (paperV_lt_one r).le (capTau_bounds hS r).1 (capTau_bounds hS r).2

end
end RicciVerification.Compact
