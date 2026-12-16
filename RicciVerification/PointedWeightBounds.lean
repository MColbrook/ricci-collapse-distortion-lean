module

public import RicciVerification.PointedGrowingScalarBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplicative control of the actual sine-capped source weights.
The logarithm comparison reuses Mathlib's proved strict concavity of log.
These estimates concern the exact coefficient family, including the axis;
they do not assume any growing-chart distance or metric comparison. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 theorem capped_log_bounds {R t : ℝ} (hR : 0 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t*(100+Real.log (1+R)) ≤ 100+Real.log (1+t*R) ∧
      100+Real.log (1+t*R) ≤ 100+Real.log (1+R) := by
  have hblend : t*(1+R)+(1-t)*1 = 1+t*R := by ring
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1+R : ℝ) ∈ Set.Ioi 0 from add_pos_of_pos_of_nonneg zero_lt_one hR)
    (show (1 : ℝ) ∈ Set.Ioi 0 from by norm_num)
    ht0 (sub_nonneg.mpr ht1) (by ring : t+(1-t)=1)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at hc
  rw [hblend] at hc
  have hmul : t*R ≤ R := by nlinarith only [mul_nonneg hR (sub_nonneg.mpr ht1)]
  have hlog := Real.log_le_log (by positivity : 0 < 1+t*R)
    (show 1+t*R ≤ 1+R by linarith)
  constructor <;> nlinarith only [hc,hlog,ht1]

 theorem capU_bounds_of_radialScale {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (hσ0 : 0 ≤ PoleRegularity.radialScale (poleParameters z))
    (hσ1 : PoleRegularity.radialScale (poleParameters z) ≤ 1) :
    PoleRegularity.radialScale (poleParameters z)^2*Cartesian.baseU z.2 ≤ capU z ∧
      capU z ≤ Cartesian.baseU z.2 := by
  have hs : PoleRegularity.radialScale (poleParameters z)^2 ≤ 1 := by
    nlinarith only [sq_nonneg (PoleRegularity.radialScale (poleParameters z)-1),hσ0,hσ1,
      mul_nonneg hσ0 (sub_nonneg.mpr hσ1)]
  have hR : 0 ≤ ‖firstLinear p m z.2‖^2 := sq_nonneg _
  have hm := mul_nonneg hR (sub_nonneg.mpr hs)
  change _*(1+Cartesian.radiusSquared z.2) ≤
      1+‖firstLinear p m z.2‖^2*PoleRegularity.radialScale (poleParameters z)^2 ∧
    1+‖firstLinear p m z.2‖^2*PoleRegularity.radialScale (poleParameters z)^2 ≤
      1+Cartesian.radiusSquared z.2
  rw [← firstLinear_norm_sq]
  constructor <;> nlinarith only [hs,hm]

 theorem capL_bounds_of_radialScale {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (hσ0 : 0 ≤ PoleRegularity.radialScale (poleParameters z))
    (hσ1 : PoleRegularity.radialScale (poleParameters z) ≤ 1) :
    PoleRegularity.radialScale (poleParameters z)^2*Cartesian.baseL z.2 ≤ capL z ∧
      capL z ≤ Cartesian.baseL z.2 := by
  have hs : PoleRegularity.radialScale (poleParameters z)^2 ≤ 1 := by
    nlinarith only [mul_nonneg hσ0 (sub_nonneg.mpr hσ1),hσ0,hσ1]
  have h := capped_log_bounds (sq_nonneg ‖firstLinear p m z.2‖)
    (sq_nonneg (PoleRegularity.radialScale (poleParameters z))) hs
  change _*(100+Real.log (1+Cartesian.radiusSquared z.2)) ≤
      100+Real.log (1+‖firstLinear p m z.2‖^2*PoleRegularity.radialScale (poleParameters z)^2) ∧
    100+Real.log (1+‖firstLinear p m z.2‖^2*PoleRegularity.radialScale (poleParameters z)^2) ≤
      100+Real.log (1+Cartesian.radiusSquared z.2)
  rw [← firstLinear_norm_sq]
  simpa only [mul_comm] using h

 theorem capA_bounds_of_radialScale {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (hσ0 : 0 < PoleRegularity.radialScale (poleParameters z))
    (hσ1 : PoleRegularity.radialScale (poleParameters z) ≤ 1) :
    Cartesian.horizontalWeight z.2 ≤ capA z ∧
      capA z ≤ (PoleRegularity.radialScale (poleParameters z)^2)^(-(1:ℝ)/8)*
        Cartesian.horizontalWeight z.2 := by
  have hL := capL_bounds_of_radialScale z hσ0.le hσ1
  constructor
  · exact Real.rpow_le_rpow_of_nonpos (capL_pos z) hL.2 (by norm_num)
  · have hb := Real.rpow_le_rpow_of_nonpos
      (mul_pos (sq_pos_of_pos hσ0) (Cartesian.baseL_pos z.2)) hL.1
      (by norm_num : (-(1:ℝ)/8) ≤ 0)
    rw [Real.mul_rpow (sq_nonneg _) (Cartesian.baseL_pos z.2).le] at hb
    exact hb

#print axioms capped_log_bounds
#print axioms capU_bounds_of_radialScale
#print axioms capL_bounds_of_radialScale
#print axioms capA_bounds_of_radialScale

end
end RicciVerification.Pointed
