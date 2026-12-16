module

public import RicciVerification.CompactMetric
public import RicciVerification.WarpAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar bounds for Proposition 5.1, with the original functions and the
actual compact construction's `κ`. These do not identify a Ricci tensor.
The geometric connection and curvature calculation must supply that
identification separately. All numerical steps produce Lean proof terms.
The logarithm, real-power, and ordered-field infrastructure is reused from
the pinned Mathlib dependency under Apache-2.0.
-/

@[expose] public section

namespace RicciVerification.Compact
noncomputable section

theorem paperL_le_linear {r : ℝ} (hr : 0 ≤ r) : paperL r ≤ 100 + 2 * r := by
  have hU := paperU_pos r
  have hs : Real.sqrt (paperU r) ≤ r + 1 := by
    have h : paperU r ≤ (r + 1)^2 := by dsimp [paperU]; nlinarith
    have ht := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by linarith : 0 ≤ r + 1)] at ht
    exact ht
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hU)
  rw [Real.log_sqrt hU.le] at hl
  dsimp [paperL]
  linarith

theorem paperL_le_at_radius {S r : ℝ} (hr : 0 ≤ r) (hrS : r ≤ S) :
    paperL r ≤ paperL S := by
  have hU : paperU r ≤ paperU S := by dsimp [paperU]; nlinarith
  simpa only [paperL, add_comm] using
    add_le_add_left (Real.log_le_log (paperU_pos r) hU) 100

theorem paperL_le_square {S r : ℝ} (hS : 16 ≤ S) (hr : 0 ≤ r) (hrS : r ≤ S) :
    paperL r ≤ S^2 := by
  have hL := (paperL_le_at_radius hr hrS).trans (paperL_le_linear (by linarith : 0 ≤ S))
  nlinarith [sq_nonneg (S - 16)]

theorem κ_square {S : ℝ} (hS : 0 < S) : (κ S)^2 = S⁻¹ := by
  dsimp [κ]
  rw [← Real.rpow_mul_natCast hS.le]
  norm_num [Real.rpow_neg_one]

theorem κ_fourth {S : ℝ} (hS : 0 < S) : (κ S)^4 = (S^2)⁻¹ := by
  calc
    _ = ((κ S)^2)^2 := by ring
    _ = (S⁻¹)^2 := by rw [κ_square hS]
    _ = _ := by rw [inv_pow]

theorem paperA_eighth_power (r : ℝ) : (paperA r)^8 = (paperL r)⁻¹ := by
  unfold paperA
  rw [← Real.rpow_mul_natCast (paperL_pos r).le]
  norm_num [Real.rpow_neg_one]

theorem κ_div_a_square_fourth {S : ℝ} (hS : 0 < S) (r : ℝ) :
    (κ S / (paperA r)^2)^4 = paperL r / S^2 := by
  rw [div_pow, κ_fourth hS, ← pow_mul, show 2 * 4 = 8 by decide, paperA_eighth_power]
  field_simp [(paperL_pos r).ne', hS.ne']

/-- An explicit sufficient threshold for the source's uniform smallness
condition; it holds on the entire meridian, including both poles. -/
theorem κ_div_a_square_le_one {S r : ℝ} (hS : 16 ≤ S) (hr : 0 ≤ r) (hrS : r ≤ S) :
    κ S / (paperA r)^2 ≤ 1 := by
  have hp : 0 < S := by linarith
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num : (0 : ℝ) ≤ 1)
  rw [κ_div_a_square_fourth hp, one_pow]
  exact (div_le_one (sq_pos_of_pos hp)).mpr (paperL_le_square hS hr hrS)

theorem paperA_le_one (r : ℝ) : paperA r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [paperL_ge_hundred r]) (by norm_num)

theorem paper_structure_le_twentieth (r : ℝ) : paperB r / (paperA r)^2 ≤ 1 / 20 := by
  have hU := paperU_ge_one r
  have hL := paperL_ge_hundred r
  have hp : 0 < 4 * paperU r * paperL r := by positivity
  have hprod : 400 ≤ 4 * paperU r * paperL r := by nlinarith
  have hs : (paperB r / (paperA r)^2)^2 ≤ (1 / 20 : ℝ)^2 := by
    rw [paper_structure_square]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 1/20) hs

def intrinsicHorizontalGain (m S r : ℝ) : ℝ :=
  2 * (m + 1) * κ S / (paperA r)^2 -
    (2 * paperB r * κ S + (κ S)^2) / (2 * (paperA r)^4)

theorem intrinsicHorizontalGain_factor (m S r : ℝ) :
    intrinsicHorizontalGain m S r = (κ S / (paperA r)^2) *
      (2 * (m + 1) - paperB r / (paperA r)^2 - κ S / (2 * (paperA r)^2)) := by
  unfold intrinsicHorizontalGain
  field_simp [(paperA_pos r).ne']
  ring

theorem intrinsicHorizontalGain_ge_κ {m S r : ℝ} (hm : 1 ≤ m)
    (hS : 16 ≤ S) (hr : 0 ≤ r) (hrS : r ≤ S) :
    κ S ≤ intrinsicHorizontalGain m S r := by
  have hk := κ_pos (show 0 < S by linarith)
  have ha := paperA_pos r
  have ha1 := paperA_le_one r
  have hratio := κ_div_a_square_le_one hS hr hrS
  have hb := paper_structure_le_twentieth r
  have hfactor : 1 ≤ 2 * (m + 1) - paperB r / (paperA r)^2 -
      κ S / (2 * (paperA r)^2) := by
    have he : κ S / (2 * (paperA r)^2) = (κ S / (paperA r)^2) / 2 := by ring
    rw [he]
    linarith
  have hsq : (paperA r)^2 ≤ 1 := by nlinarith
  have hbase : κ S ≤ κ S / (paperA r)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith
  rw [intrinsicHorizontalGain_factor]
  exact hbase.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hfactor (div_nonneg hk.le (sq_nonneg _)))

theorem κ_ge_inv {S : ℝ} (hS : 1 ≤ S) : S⁻¹ ≤ κ S := by
  have h := Real.rpow_le_rpow_of_exponent_le hS (show -(1 : ℝ) ≤ -(1 : ℝ)/2 by norm_num)
  simpa only [Real.rpow_neg_one, κ] using h

theorem horizontal_error_margin {S : ℝ} (hS : 16 ≤ S) :
    1 / (2 * S^2) ≤ κ S - 1 / S^2 := by
  have hp : 0 < S := by linarith
  have hk := κ_ge_inv (show 1 ≤ S by linarith)
  have hbase : 1 / (2 * S^2) ≤ S⁻¹ - 1 / S^2 := by
    field_simp [hp.ne']
    nlinarith
  linarith

theorem central_error_margin {S : ℝ} (hS : 16 ≤ S) :
    1 / (2 * S^2) ≤ (κ S)^2 / 2 - (203 / 200 : ℝ) / S^2 := by
  have hp : 0 < S := by linarith
  rw [κ_square hp]
  field_simp [hp.ne']
  nlinarith

def capTau (S r : ℝ) : ℝ := paperB r / (paperB r + κ S)

theorem capTau_bounds {S : ℝ} (hS : 0 < S) (r : ℝ) :
    0 ≤ capTau S r ∧ capTau S r ≤ 1 := by
  have hb := paperB_pos r
  have hk := κ_pos hS
  have hc : 0 < paperB r + κ S := by positivity
  constructor
  · exact div_nonneg hb.le hc.le
  · exact (div_le_one hc).mpr (by linarith)

/-- The source's radial lower bound survives replacing `b` by `b+κ`.
It is a scalar coefficient statement, to be linked to actual curvature. -/
theorem capped_radial_margin {m p L v τ : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    777 / 4000 ≤ p * (3 / 2 - 5 * v / 4) +
      2 * m * (qCoeff L - (2 * qCoeff L + (qCoeff L)^2 + dqCoeff L) * v) +
      τ * (hCoeff L - (2 * hCoeff L + (hCoeff L)^2 + dhCoeff L) * v) := by
  have hq0 := (qCoeff_bounds hL).1.le
  have hh0 : 0 ≤ hCoeff L := by linarith [(hCoeff_bounds hL).1]
  have hdq0 := (dqCoeff_bounds hL).1
  have hdh0 := (dhCoeff_bounds hL).1
  have hf : (1 / 4 : ℝ) ≤ 3 / 2 - 5 * v / 4 := by linarith
  have hpf := mul_le_mul_of_nonneg_left hf (show 0 ≤ p by linarith)
  have hqc0 : 0 ≤ 2 * qCoeff L + (qCoeff L)^2 + dqCoeff L := by positivity
  have hhc0 : 0 ≤ 2 * hCoeff L + (hCoeff L)^2 + dhCoeff L := by positivity
  have hqv := mul_le_mul_of_nonneg_left hv1 hqc0
  have hhv := mul_le_mul_of_nonneg_left hv1 hhc0
  have hqlower : -(qCoeff L + (qCoeff L)^2 + dqCoeff L) ≤
      qCoeff L - (2 * qCoeff L + (qCoeff L)^2 + dqCoeff L) * v := by linarith
  have hmq := mul_le_mul_of_nonneg_left hqlower (show 0 ≤ 2 * m by positivity)
  have hhlower : -(hCoeff L + (hCoeff L)^2 + dhCoeff L) ≤
      hCoeff L - (2 * hCoeff L + (hCoeff L)^2 + dhCoeff L) * v := by linarith
  have hτh := mul_le_mul_of_nonneg_left hhlower hτ0
  have hτcost := mul_le_mul_of_nonneg_right hτ1
    (show 0 ≤ hCoeff L + (hCoeff L)^2 + dhCoeff L by positivity)
  have hcost := radialCost_bound hm0 hm2 hL
  unfold radialCost at hcost
  nlinarith

theorem capped_scaled_mean_curvature_lower {m p L v τ : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    p / 2 - 41 / 40 ≤ p * (1 - v / 2) - (2 * m * qCoeff L + τ * hCoeff L) * v := by
  have hq0 := (qCoeff_bounds hL).1.le
  have hh0 : 0 ≤ hCoeff L := by linarith [(hCoeff_bounds hL).1]
  have hA := (aCoeff_bounds hm0 hm2 hL).2
  have hτh := mul_le_mul_of_nonneg_right hτ1 hh0
  have hnonneg : 0 ≤ 2 * m * qCoeff L + τ * hCoeff L := by positivity
  have hAv := mul_le_mul_of_nonneg_left hv1 hnonneg
  have hpf := mul_le_mul_of_nonneg_left (show (1 : ℝ)/2 ≤ 1 - v/2 by linarith)
    (show 0 ≤ p by linarith)
  unfold aCoeff at hA
  nlinarith

end
end RicciVerification.Compact
