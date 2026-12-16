module

public import RicciVerification.CompactTangentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four quantitative scalar entries in the compact source Ricci calculation.
The functions and all their derivatives are the original ones. The parameter
`t` represents the squared meridian derivative. No Ricci tensor is defined
or assumed here; identification with the actual tensor is a separate proof.
All numerical bounds are proved in Lean with exact rational constants. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Compact
noncomputable section

def cappedSphericalExpression (m p S r : ℝ) : ℝ :=
  (p - 1) * (1 - (deriv paperF r)^2) / (paperF r)^2 - deriv (deriv paperF) r / paperF r -
    (2 * m * (deriv paperA r / paperA r) + deriv (cappedB S) r / cappedB S r) *
      (deriv paperF r / paperF r)

def sineRadialEntry (m p S r t : ℝ) : ℝ :=
  t * cappedRadialDerivativeExpression m p S r + (r * cappedMeanCurvature m p S r) / S^2

def sineSphericalEntry (m p S r t : ℝ) : ℝ :=
  t * cappedSphericalExpression m p S r + (1 - t) * (p - 1) / (paperF r)^2 +
    (r * (deriv paperF r / paperF r)) / S^2

def sineHorizontalEntry (m p S r t : ℝ) : ℝ :=
  t * (cappedHorizontalWarp m p S r - (paperB r / (paperA r)^2)^2 / 2) +
    intrinsicHorizontalGain m S r -
    (r^2 * (paperB r / (paperA r)^2)^2 / 2 - r * (deriv paperA r / paperA r)) / S^2

def sineCentralEntry (m p S r t : ℝ) : ℝ :=
  m * (cappedB S r)^2 / (2 * (paperA r)^4) + t * cappedCentralWarp m p S r +
    (r * (deriv (cappedB S) r / cappedB S r)) / S^2

theorem paperF_scaled_logDerivative {r : ℝ} (hr : r ≠ 0) :
    r * (deriv paperF r / paperF r) = 1 - paperV r / 2 := by
  rw [paperF_deriv_ratio hr]
  unfold paperV paperEta
  field_simp [hr, (paperU_pos r).ne']

theorem paperF_scaled_logDerivative_lower {r : ℝ} (hr : r ≠ 0) :
    (1 : ℝ)/2 ≤ r * (deriv paperF r / paperF r) := by
  rw [paperF_scaled_logDerivative hr]
  linarith [paperV_lt_one r]

theorem cappedSphericalExpression_nonneg {S r m p : ℝ} (hS : 0 < S)
    (hr : 0 < r) (hm : 0 ≤ m) (hp : 1 ≤ p) : 0 ≤ cappedSphericalExpression m p S r := by
  have hf := paperF_pos hr
  have hfp := paperF_deriv_bounds r
  have hfsq : (deriv paperF r)^2 ≤ 1 := by nlinarith
  have hsec : 0 ≤ (p - 1) * (1 - (deriv paperF r)^2) / (paperF r)^2 := by positivity
  have hff : 0 ≤ -(deriv (deriv paperF) r / paperF r) := by
    have h := paperF_secondDeriv_ratio hr.ne'
    have hpv := paperV_lt_one r
    have hu := paperU_pos r
    rw [neg_div] at h
    nlinarith
  have hL := paperL_pos r
  have heta := paperEta_nonneg hr.le
  have ha : deriv paperA r / paperA r ≤ 0 := by
    rw [paperA_deriv_ratio]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) heta
  have hb : deriv paperB r / paperB r ≤ 0 := by
    rw [paperB_deriv_ratio]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) heta
  have hc : deriv (cappedB S) r / cappedB S r ≤ 0 := by
    rw [cappedB_deriv_ratio hS]
    exact mul_nonpos_of_nonneg_of_nonpos (capTau_bounds hS r).1 hb
  have hgroup : 2 * m * (deriv paperA r / paperA r) + deriv (cappedB S) r / cappedB S r ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha) hc
  have hcross := mul_nonpos_of_nonpos_of_nonneg hgroup (div_nonneg hfp.1.le hf.le)
  unfold cappedSphericalExpression
  linarith

theorem sineRadialEntry_lower {m p S r t : ℝ} (hS : 16 ≤ S) (hr : 0 < r)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (ht : 0 ≤ t) :
    1 / (2 * S^2) ≤ sineRadialEntry m p S r t := by
  have hs : 0 < S := by linarith
  have hu := paperU_pos r
  have hR := cappedRadialDerivativeExpression_margin hs hr.ne' hm0 hm2 hp
  have hR0 : 0 ≤ cappedRadialDerivativeExpression m p S r := by nlinarith
  have hP := cappedMeanCurvature_scaled_lower hs hr.ne' hm0 hm2 hp
  have hP' : (1 : ℝ)/2 ≤ r * cappedMeanCurvature m p S r := by linarith
  have hb := div_le_div_of_nonneg_right hP' (sq_nonneg S)
  have he : (1 / (2 * S^2) : ℝ) = ((1 : ℝ)/2) / S^2 := by ring
  rw [he]
  unfold sineRadialEntry
  exact hb.trans (le_add_of_nonneg_left (mul_nonneg ht hR0))

theorem sineSphericalEntry_lower {m p S r t : ℝ} (hS : 0 < S) (hr : 0 < r)
    (hm : 0 ≤ m) (hp : 1 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / (2 * S^2) ≤ sineSphericalEntry m p S r t := by
  have hnon := cappedSphericalExpression_nonneg hS hr hm hp
  have hterm : 0 ≤ (1 - t) * (p - 1) / (paperF r)^2 := by positivity
  have hb := div_le_div_of_nonneg_right (paperF_scaled_logDerivative_lower hr.ne') (sq_nonneg S)
  have he : (1 / (2 * S^2) : ℝ) = ((1 : ℝ)/2) / S^2 := by ring
  rw [he]
  unfold sineSphericalEntry
  have ht := mul_nonneg ht0 hnon
  linarith

theorem sineHorizontalEntry_lower {m p S r t : ℝ} (hS : 16 ≤ S)
    (hr : 0 < r) (hrS : r ≤ S) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (hp : 9 ≤ p) (ht : 0 ≤ t) :
    1 / (2 * S^2) ≤ sineHorizontalEntry m p S r t := by
  have hs : 0 < S := by linarith
  have hM := cappedHorizontalWarp_margin hs hr (by linarith : 0 ≤ m) hm2 hp
  have hM0 : 0 ≤ cappedHorizontalWarp m p S r - (paperB r / (paperA r)^2)^2 / 2 :=
    (derivativeMargin_pos r).le.trans hM
  have hgain := intrinsicHorizontalGain_ge_κ hm1 hS hr.le hrS
  have hloss : r^2 * (paperB r / (paperA r)^2)^2 / 2 - r * (deriv paperA r / paperA r) ≤ 1 :=
    (horizontal_meridian_loss r).trans (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hloss (sq_nonneg S)
  have hbase := horizontal_error_margin hS
  have ht0 := mul_nonneg ht hM0
  unfold sineHorizontalEntry
  linarith

theorem intrinsicCentral_ge_κ_square {m S r : ℝ} (hS : 0 < S) (hm : 1 ≤ m) :
    (κ S)^2 / 2 ≤ m * (cappedB S r)^2 / (2 * (paperA r)^4) := by
  have hk := κ_pos hS
  have hb := paperB_pos r
  have hc : κ S ≤ cappedB S r := by unfold cappedB; linarith
  have hc0 := cappedB_pos hS r
  have hcsq : (κ S)^2 ≤ (cappedB S r)^2 := pow_le_pow_left₀ hk.le hc 2
  have ham := paperA_le_one r
  have ha0 := paperA_pos r
  have haf : (paperA r)^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha0.le ham 4
  have hmul := mul_le_mul_of_nonneg_left haf (sq_nonneg (κ S))
  have hmcsq := mul_le_mul_of_nonneg_right hm (sq_nonneg (cappedB S r))
  apply (le_div_iff₀ (show 0 < 2 * (paperA r)^4 by positivity)).mpr
  nlinarith

theorem sineCentralEntry_lower {m p S r t : ℝ} (hS : 16 ≤ S) (hr : 0 < r)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (ht : 0 ≤ t) :
    1 / (2 * S^2) ≤ sineCentralEntry m p S r t := by
  have hs : 0 < S := by linarith
  have hlead := intrinsicCentral_ge_κ_square (r := r) hs hm1
  have hW := cappedCentralWarp_nonneg hs hr.ne' (by linarith : 0 ≤ m) hm2 hp
  have herr := (cappedB_scaled_logDerivative_bounds hs r).1
  have hdiv := div_le_div_of_nonneg_right herr (sq_nonneg S)
  simp only [neg_div] at hdiv
  have hbase := central_error_margin hS
  have ht0 := mul_nonneg ht hW
  unfold sineCentralEntry
  linarith

end
end RicciVerification.Compact
