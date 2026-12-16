module

public import RicciVerification.CompactDerivativeBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual tangential derivative bounds for the capped compact construction.
No Ricci tensor formula is assumed or defined here. These are inequalities
about original warps and their actual derivatives, for the later geometric
Ricci calculation. All algebra produces kernel-checkable proof terms. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Compact
noncomputable section

def uncappedHorizontalWarp (m p r : ℝ) : ℝ :=
  -(deriv (deriv paperA) r / paperA r) + (deriv paperA r / paperA r)^2 -
    (p * (deriv paperF r / paperF r) + 2 * m * (deriv paperA r / paperA r) +
      deriv paperB r / paperB r) * (deriv paperA r / paperA r)

def cappedHorizontalWarp (m p S r : ℝ) : ℝ :=
  -(deriv (deriv paperA) r / paperA r) + (deriv paperA r / paperA r)^2 -
    cappedMeanCurvature m p S r * (deriv paperA r / paperA r)

def uncappedCentralWarp (m p r : ℝ) : ℝ :=
  -(deriv (deriv paperB) r / paperB r) -
    (p * (deriv paperF r / paperF r) + 2 * m * (deriv paperA r / paperA r)) *
      (deriv paperB r / paperB r)

def cappedCentralWarp (m p S r : ℝ) : ℝ :=
  -(deriv (deriv (cappedB S)) r / cappedB S r) -
    (p * (deriv paperF r / paperF r) + 2 * m * (deriv paperA r / paperA r)) *
      (deriv (cappedB S) r / cappedB S r)

theorem cappedCentralWarp_eq {S : ℝ} (hS : 0 < S) (m p r : ℝ) :
    cappedCentralWarp m p S r = capTau S r * uncappedCentralWarp m p r := by
  unfold cappedCentralWarp uncappedCentralWarp
  rw [cappedB_deriv_ratio hS, cappedB_secondDeriv_ratio hS]
  ring

theorem uncappedCentralWarp_scaled_lower {r m p : ℝ} (hr : r ≠ 0)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    2 ≤ paperU r * uncappedCentralWarp m p r := by
  have h := centralDerivativeExpression_scaled_lower hr hm0 hm2 hp
  have he : centralDerivativeExpression m p r = uncappedCentralWarp m p r +
      m * (paperB r / (paperA r)^2)^2 / 2 := by
    unfold centralDerivativeExpression uncappedCentralWarp
    ring
  have hq := qCoeff_bounds (paperL_ge_hundred r)
  have hmq := mul_le_mul hm2 hq.2 hq.1.le (by norm_num : (0 : ℝ) ≤ 2)
  have hs := paper_scaled_structure_square r
  rw [he, mul_add] at h
  have heq : paperU r * (m * (paperB r / (paperA r)^2)^2 / 2) =
      m * qCoeff (paperL r) / 2 := by rw [← hs]; ring
  rw [heq] at h
  linarith

theorem cappedCentralWarp_nonneg {S r m p : ℝ} (hS : 0 < S) (hr : r ≠ 0)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) : 0 ≤ cappedCentralWarp m p S r := by
  rw [cappedCentralWarp_eq hS]
  have hu := paperU_pos r
  have h := uncappedCentralWarp_scaled_lower hr hm0 hm2 hp
  have hw : 0 ≤ uncappedCentralWarp m p r := by nlinarith
  exact mul_nonneg (capTau_bounds hS r).1 hw

theorem cappedHorizontalWarp_ge {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (m p : ℝ) :
    uncappedHorizontalWarp m p r ≤ cappedHorizontalWarp m p S r := by
  have hL := paperL_pos r
  have ha : deriv paperA r / paperA r ≤ 0 := by
    rw [paperA_deriv_ratio]
    have he := paperEta_nonneg hr
    have hq : 0 ≤ 1 / (4 * paperL r) := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) he
  have hb : deriv paperB r / paperB r ≤ 0 := by
    rw [paperB_deriv_ratio]
    have he := paperEta_nonneg hr
    have hh : 0 ≤ 1 + 3 / (2 * paperL r) := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) he
  have ht := (capTau_bounds hS r).2
  have hc : deriv paperB r / paperB r ≤ deriv (cappedB S) r / cappedB S r := by
    rw [cappedB_deriv_ratio hS]
    have h := mul_le_mul_of_nonpos_right ht hb
    simpa only [one_mul] using h
  have he : cappedHorizontalWarp m p S r - uncappedHorizontalWarp m p r =
      (deriv paperB r / paperB r - deriv (cappedB S) r / cappedB S r) *
        (deriv paperA r / paperA r) := by
    unfold cappedHorizontalWarp uncappedHorizontalWarp cappedMeanCurvature
    ring
  have hprod := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc) ha
  linarith

theorem cappedHorizontalWarp_margin {S r m p : ℝ} (hS : 0 < S) (hr : 0 < r)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    derivativeMargin r ≤ cappedHorizontalWarp m p S r - (paperB r / (paperA r)^2)^2 / 2 := by
  have h := (derivativeExpressions_uniform_lower hr hm0 hm2 hp).2.1
  have hc := cappedHorizontalWarp_ge hS hr.le m p
  have he : horizontalDerivativeExpression m p r =
      uncappedHorizontalWarp m p r - (paperB r / (paperA r)^2)^2 / 2 := rfl
  rw [he] at h
  linarith

theorem cappedB_scaled_logDerivative {S : ℝ} (hS : 0 < S) (r : ℝ) :
    r * (deriv (cappedB S) r / cappedB S r) =
      -capTau S r * hCoeff (paperL r) * paperV r := by
  rw [cappedB_deriv_ratio hS, paperB_deriv_ratio]
  unfold paperEta paperV hCoeff
  field_simp [(paperU_pos r).ne', (paperL_pos r).ne']

theorem cappedB_scaled_logDerivative_bounds {S : ℝ} (hS : 0 < S) (r : ℝ) :
    -(203 / 200 : ℝ) ≤ r * (deriv (cappedB S) r / cappedB S r) ∧
      r * (deriv (cappedB S) r / cappedB S r) ≤ 0 := by
  rw [cappedB_scaled_logDerivative hS]
  obtain ⟨hτ0, hτ1⟩ := capTau_bounds hS r
  obtain ⟨hh1, hh⟩ := hCoeff_bounds (paperL_ge_hundred r)
  have hh0 : 0 ≤ hCoeff (paperL r) := by linarith
  have hv0 := paperV_nonneg r
  have hv1 := (paperV_lt_one r).le
  have hτh := mul_le_mul_of_nonneg_right hτ1 hh0
  have hprod := mul_le_mul_of_nonneg_left hv1 (mul_nonneg hτ0 hh0)
  have hnonneg := mul_nonneg (mul_nonneg hτ0 hh0) hv0
  constructor <;> nlinarith

theorem paperA_scaled_logDerivative (r : ℝ) :
    r * (deriv paperA r / paperA r) = -qCoeff (paperL r) * paperV r := by
  rw [paperA_deriv_ratio]
  unfold paperEta paperV qCoeff
  field_simp [(paperU_pos r).ne', (paperL_pos r).ne']

theorem horizontal_meridian_loss (r : ℝ) :
    r^2 * (paperB r / (paperA r)^2)^2 / 2 - r * (deriv paperA r / paperA r) ≤ 3 / 800 := by
  have hq := qCoeff_bounds (paperL_ge_hundred r)
  have hv := (paperV_lt_one r).le
  have hprod := mul_le_mul_of_nonneg_left hv hq.1.le
  have heq : r^2 * (paperB r / (paperA r)^2)^2 / 2 = qCoeff (paperL r) * paperV r / 2 := by
    rw [paper_structure_square]
    unfold qCoeff paperV
    field_simp [(paperU_pos r).ne', (paperL_pos r).ne']
  rw [heq, paperA_scaled_logDerivative]
  nlinarith

end
end RicciVerification.Compact
