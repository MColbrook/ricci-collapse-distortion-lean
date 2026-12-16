module

public import RicciVerification.CompactCoefficientBounds
public import RicciVerification.PolarMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit squared fibre-weight bounds for the actual compact model.
For S≥1 each compact fibre direction has length coefficient at most sqrt S.
These are proved scalar estimates; the geometric fibre diameter and GH
projection comparison require their separate path-distance arguments. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.Compact
noncomputable section

theorem paperF_square_le_abs (r : ℝ) : (paperF r)^2 ≤ |r| := by
  have hU := paperU_pos r
  have hroot := Real.sq_sqrt hU.le
  have hroot0 := Real.sqrt_nonneg (paperU r)
  have har := abs_nonneg r
  have hs : |r| ≤ Real.sqrt (paperU r) := by
    have hsq := sq_abs r
    have hUr : r^2 ≤ paperU r := by dsimp [paperU]; linarith
    nlinarith
  rw [Cartesian.paperF_square,
    show (-(1 : ℝ)/2) = -((1 : ℝ)/2) by ring,
    Real.rpow_neg hU.le, ← Real.sqrt_eq_rpow]
  apply (mul_inv_le_iff₀ (Real.sqrt_pos.mpr hU)).mpr
  have hb := mul_le_mul_of_nonneg_left hs har
  simpa only [← pow_two, sq_abs] using hb

theorem paperF_square_le_radius {S r : ℝ} (hr : |r| ≤ S) : (paperF r)^2 ≤ S :=
  (paperF_square_le_abs r).trans hr

theorem κ_le_one {S : ℝ} (hS : 1 ≤ S) : κ S ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hS (by norm_num)

theorem paperB_le_twentieth (r : ℝ) : paperB r ≤ 1/20 := by
  have ha := paperA_pos r
  have ha1 := paperA_le_one r
  have hb := (div_le_iff₀ (sq_pos_of_pos ha)).mp (paper_structure_le_twentieth r)
  nlinarith

theorem horizontalWeight_le_radius {S : ℝ} (hS : 1 ≤ S) (r : ℝ) :
    (paperA r)^2 / κ S ≤ S := by
  have hs : 0 < S := by linarith
  have hk := κ_pos hs
  have hk1 := κ_le_one hS
  have ha := paperA_pos r
  have ha1 := paperA_le_one r
  have hks : S * (κ S)^2 = 1 := by rw [κ_square hs]; field_simp
  have hkk : (κ S)^2 ≤ κ S := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hkk hs.le
  apply (div_le_iff₀ hk).mpr
  nlinarith

theorem verticalWeight_le_radius {S : ℝ} (hS : 1 ≤ S) (r : ℝ) :
    (paperB r + κ S)^2 / (4 * (κ S)^2) ≤ S := by
  have hs : 0 < S := by linarith
  have hk := κ_pos hs
  have hk1 := κ_le_one hS
  have hb := paperB_pos r
  have hb1 := paperB_le_twentieth r
  have hks : S * (κ S)^2 = 1 := by rw [κ_square hs]; field_simp
  apply (div_le_iff₀ (by positivity : 0 < 4 * (κ S)^2)).mpr
  nlinarith

#print axioms paperF_square_le_abs
#print axioms paperF_square_le_radius
#print axioms horizontalWeight_le_radius
#print axioms verticalWeight_le_radius

end
end RicciVerification.Compact
