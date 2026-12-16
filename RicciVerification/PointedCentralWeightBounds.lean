module

public import RicciVerification.PointedWeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Control of the exact central weight under the sine radial cap.
This is a scalar consequence of the actual positive coefficient formulas;
no central metric, length, or ambient-distance estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 theorem capB_bounds_of_radialScale {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (hσ0 : 0 < PoleRegularity.radialScale (poleParameters z))
    (hσ1 : PoleRegularity.radialScale (poleParameters z) ≤ 1) :
    Cartesian.centralWeight z.2 ≤ capB z ∧
      capB z ≤ (PoleRegularity.radialScale (poleParameters z)^2)^(-(5:ℝ)/4)*
        Cartesian.centralWeight z.2 := by
  let t : ℝ := PoleRegularity.radialScale (poleParameters z)^2
  have ht : 0 < t := sq_pos_of_pos hσ0
  have hU := capU_bounds_of_radialScale z hσ0.le hσ1
  have hL := capL_bounds_of_radialScale z hσ0.le hσ1
  have hUn : 0 ≤ (Cartesian.baseU z.2)^(-(1:ℝ)/2) := Real.rpow_nonneg (Cartesian.baseU_pos z.2).le _
  have hLn : 0 ≤ (Cartesian.baseL z.2)^(-(3:ℝ)/4) := Real.rpow_nonneg (Cartesian.baseL_pos z.2).le _
  have htUn : 0 ≤ t^(-(1:ℝ)/2) := Real.rpow_nonneg ht.le _
  have htLn : 0 ≤ t^(-(3:ℝ)/4) := Real.rpow_nonneg ht.le _
  have hu0 := Real.rpow_le_rpow_of_nonpos (capU_pos z) hU.2
    (by norm_num : (-(1:ℝ)/2) ≤ 0)
  have hl0 := Real.rpow_le_rpow_of_nonpos (capL_pos z) hL.2
    (by norm_num : (-(3:ℝ)/4) ≤ 0)
  have hu1 := Real.rpow_le_rpow_of_nonpos
    (mul_pos ht (Cartesian.baseU_pos z.2)) hU.1
    (by norm_num : (-(1:ℝ)/2) ≤ 0)
  have hl1 := Real.rpow_le_rpow_of_nonpos
    (mul_pos ht (Cartesian.baseL_pos z.2)) hL.1
    (by norm_num : (-(3:ℝ)/4) ≤ 0)
  rw [Real.mul_rpow ht.le (Cartesian.baseU_pos z.2).le] at hu1
  rw [Real.mul_rpow ht.le (Cartesian.baseL_pos z.2).le] at hl1
  have htprod : t^(-(1:ℝ)/2)*t^(-(3:ℝ)/4) = t^(-(5:ℝ)/4) := by
    rw [← Real.rpow_add ht]
    congr 1 <;> norm_num
  constructor
  · have hb := mul_le_mul hu0 hl0 hLn (Real.rpow_nonneg (capU_pos z).le _)
    exact mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/2)
  · have hb := mul_le_mul hu1 hl1 (Real.rpow_nonneg (capL_pos z).le _) (mul_nonneg htUn hUn)
    calc
      capB z ≤ (1/2:ℝ)*
        ((t^(-(1:ℝ)/2)*(Cartesian.baseU z.2)^(-(1:ℝ)/2))*
          (t^(-(3:ℝ)/4)*(Cartesian.baseL z.2)^(-(3:ℝ)/4))) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = t^(-(5:ℝ)/4)*Cartesian.centralWeight z.2 := by
        rw [← htprod]
        dsimp only [Cartesian.centralWeight]
        ring

#print axioms capB_bounds_of_radialScale

end
end RicciVerification.Pointed
