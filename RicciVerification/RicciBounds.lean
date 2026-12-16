module

public import RicciVerification.Definitions

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact coefficient estimates in the proof of Lemma 2.1

Source: `ricci-collapse-and-distortion.tex`, lines 198--238.
All decimal constants are exact rationals. Real parameters `m` and `p`
give stronger algebraic statements than the source's integer ranges.

These are inequalities about explicitly defined real expressions. A proof
identifying them with the geometric Ricci tensor, including extension across
the polar axis, is not supplied. All tactics used produce kernel-checked
proof terms; no native numerical oracle is used.
-/

@[expose] public section

namespace RicciVerification

theorem qCoeff_bounds {L : ℝ} (hL : 100 ≤ L) :
    0 < qCoeff L ∧ qCoeff L ≤ 1 / 400 := by
  have hLpos : 0 < L := by linarith
  constructor
  · exact div_pos (by norm_num) (by positivity)
  · unfold qCoeff
    apply (div_le_iff₀ (by positivity : 0 < 4 * L)).mpr
    nlinarith

theorem hCoeff_bounds {L : ℝ} (hL : 100 ≤ L) :
    1 ≤ hCoeff L ∧ hCoeff L ≤ 203 / 200 := by
  have hLpos : 0 < L := by linarith
  have hfrac : 0 ≤ 3 / (2 * L) := by positivity
  have hup : 3 / (2 * L) ≤ (3 / 200 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr
    nlinarith
  unfold hCoeff
  constructor <;> linarith

theorem aCoeff_bounds {m L : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2)
    (hL : 100 ≤ L) : 0 ≤ aCoeff m L ∧ aCoeff m L ≤ 41 / 40 := by
  obtain ⟨hq0, hq⟩ := qCoeff_bounds hL
  obtain ⟨hh0, hh⟩ := hCoeff_bounds hL
  have hmq : m * qCoeff L ≤ (2 : ℝ) * (1 / 400) :=
    mul_le_mul hm2 hq hq0.le (by norm_num)
  have hmq0 := mul_nonneg hm0 hq0.le
  unfold aCoeff
  constructor <;> nlinarith

theorem dqCoeff_bounds {L : ℝ} (hL : 100 ≤ L) :
    0 ≤ dqCoeff L ∧ dqCoeff L ≤ 1 / 20000 := by
  have hLpos : 0 < L := by linarith
  obtain ⟨hq0, hq⟩ := qCoeff_bounds hL
  unfold dqCoeff
  constructor
  · positivity
  · apply (div_le_iff₀ hLpos).mpr
    nlinarith

theorem dhCoeff_bounds {L : ℝ} (hL : 100 ≤ L) :
    0 ≤ dhCoeff L ∧ dhCoeff L ≤ 3 / 10000 := by
  have hLpos : 0 < L := by linarith
  obtain ⟨hh0, hh⟩ := hCoeff_bounds hL
  unfold dhCoeff
  constructor
  · exact div_nonneg (by linarith) hLpos.le
  · apply (div_le_iff₀ hLpos).mpr
    nlinarith

theorem dqCoeff_relative {L : ℝ} (hL : 100 ≤ L) :
    dqCoeff L ≤ qCoeff L / 50 := by
  have hLpos : 0 < L := by linarith
  have hq0 := (qCoeff_bounds hL).1.le
  unfold dqCoeff
  apply (div_le_iff₀ hLpos).mpr
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hL)]

theorem dhCoeff_relative {L : ℝ} (hL : 100 ≤ L) :
    dhCoeff L ≤ hCoeff L / 50 := by
  have hLpos : 0 < L := by linarith
  have hh0 : 0 ≤ hCoeff L := by linarith [(hCoeff_bounds hL).1]
  unfold dhCoeff
  apply (div_le_iff₀ hLpos).mpr
  nlinarith [mul_nonneg hh0 (sub_nonneg.mpr hL)]

/-- The loss is at most 2.05575, strictly below 2.06. -/
theorem radialCost_bound {m L : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2)
    (hL : 100 ≤ L) : radialCost m L ≤ 8223 / 4000 := by
  obtain ⟨hq0, hq⟩ := qCoeff_bounds hL
  obtain ⟨hh1, hh⟩ := hCoeff_bounds hL
  obtain ⟨hdq0, hdq⟩ := dqCoeff_bounds hL
  obtain ⟨hdh0, hdh⟩ := dhCoeff_bounds hL
  have hh0 : 0 ≤ hCoeff L := by linarith
  have hqsq := mul_le_mul hq hq hq0.le (by norm_num : (0 : ℝ) ≤ 1 / 400)
  have hhsq := mul_le_mul hh hh hh0 (by norm_num : (0 : ℝ) ≤ 203 / 200)
  have hsum0 : 0 ≤ qCoeff L + (qCoeff L)^2 + dqCoeff L := by positivity
  have hsum : qCoeff L + (qCoeff L)^2 + dqCoeff L ≤ (409 / 160000 : ℝ) := by
    nlinarith
  have hprod := mul_le_mul hm2 hsum hsum0 (by norm_num : (0 : ℝ) ≤ 2)
  unfold radialCost
  nlinarith

theorem groupExpr_lower {p A Q d v : ℝ} (hp : 9 ≤ p)
    (hA0 : 0 ≤ A) (hA : A ≤ 41 / 40) (hQ : 0 ≤ Q)
    (hd0 : 0 ≤ d) (hd : d ≤ Q / 50) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (49 / 20) * Q ≤ groupExpr p A Q d v := by
  have hcoef0 : 0 ≤ (2 + p / 2 + A) * Q + d := by positivity
  have hv := mul_le_mul_of_nonneg_left hv1 hcoef0
  have hfactor : (49 / 20 : ℝ) ≤ p / 2 - 1 - A - 1 / 50 := by linarith
  have hmult := mul_le_mul_of_nonneg_right hfactor hQ
  unfold groupExpr
  nlinarith

theorem horizontalExpr_positive {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < groupExpr p (aCoeff m L) (qCoeff L) (dqCoeff L) v - qCoeff L / 2 := by
  obtain ⟨hA0, hA⟩ := aCoeff_bounds hm0 hm2 hL
  have hq0 := (qCoeff_bounds hL).1
  have hbound := groupExpr_lower hp hA0 hA hq0.le
    (dqCoeff_bounds hL).1 (dqCoeff_relative hL) hv0 hv1
  linarith

theorem centralExpr_positive {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < groupExpr p (aCoeff m L) (hCoeff L) (dhCoeff L) v + m * qCoeff L / 2 := by
  obtain ⟨hA0, hA⟩ := aCoeff_bounds hm0 hm2 hL
  have hh0 : 0 ≤ hCoeff L := by linarith [(hCoeff_bounds hL).1]
  have hbound := groupExpr_lower hp hA0 hA hh0
    (dhCoeff_bounds hL).1 (dhCoeff_relative hL) hv0 hv1
  have hmq0 := mul_nonneg hm0 (qCoeff_bounds hL).1.le
  linarith [(hCoeff_bounds hL).1]

theorem radialExpr_lower {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    p / 4 - 8223 / 4000 ≤ radialExpr m p L v := by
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
  have hcost := radialCost_bound hm0 hm2 hL
  unfold radialCost at hcost
  unfold radialExpr
  nlinarith

/-- Positive uniform margin for the polynomial radial expression. -/
theorem radialExpr_positive_margin {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    777 / 4000 ≤ radialExpr m p L v := by
  have hl := radialExpr_lower hm0 hm2 hp hL hv0 hv1
  linarith

end RicciVerification
