module

public import RicciVerification.PointedWeightBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine Cartesian polar-block comparison for the sine cap.
The radial coefficient remains exactly one; Cauchy--Schwarz controls
its orthogonal complement. The conclusion includes the polar axis. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Pointed
noncomputable section

 theorem polar_quadratic_comparison {r2 V R D K d k t : ℝ}
    (hr : 0 ≤ r2) (hV : 0 ≤ V) (hcs : R^2 ≤ r2*V)
    (h0 : D+r2*K=1) (h1 : d+r2*k=1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hlo : t*D ≤ d) (hup : d ≤ D) :
    t*(D*V+K*R^2) ≤ d*V+k*R^2 ∧ d*V+k*R^2 ≤ D*V+K*R^2 := by
  by_cases hz : r2=0
  · have hR : R^2=0 := le_antisymm (by simpa only [hz,zero_mul] using hcs) (sq_nonneg R)
    have hD : D=1 := by simpa only [hz,zero_mul,add_zero] using h0
    have hd : d=1 := by simpa only [hz,zero_mul,add_zero] using h1
    rw [hD,hd,hR,mul_zero,add_zero,one_mul]
    have htV := mul_nonneg hV (sub_nonneg.mpr ht1)
    constructor <;> nlinarith only [htV]
  · have hrp : 0 < r2 := lt_of_le_of_ne hr (Ne.symm hz)
    have hK : r2*K=1-D := by linarith only [h0]
    have hk : r2*k=1-d := by linarith only [h1]
    have hu : 0 ≤ r2*((D*V+K*R^2)-(d*V+k*R^2)) := by
      calc
        0 ≤ (D-d)*(r2*V-R^2) := mul_nonneg (sub_nonneg.mpr hup) (sub_nonneg.mpr hcs)
        _ = r2*((D*V+K*R^2)-(d*V+k*R^2)) := by
          calc
            _ = (D-d)*r2*V+((1-D)-(1-d))*R^2 := by ring
            _ = _ := by rw [← hK,← hk]; ring
    have hl : 0 ≤ r2*((d*V+k*R^2)-t*(D*V+K*R^2)) := by
      calc
        0 ≤ (d-t*D)*(r2*V-R^2)+(1-t)*R^2 :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hcs))
            (mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg R))
        _ = r2*((d*V+k*R^2)-t*(D*V+K*R^2)) := by
          calc
            _ = (d-t*D)*r2*V+((1-d)-t*(1-D))*R^2 := by ring
            _ = _ := by rw [← hK,← hk]; ring
    constructor <;> apply (mul_le_mul_iff_left₀ hrp).mp <;> nlinarith only [hl,hu]

 theorem capD_bounds_of_radialScale {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (hσ0 : 0 ≤ PoleRegularity.radialScale (poleParameters z))
    (hσ1 : PoleRegularity.radialScale (poleParameters z) ≤ 1) :
    PoleRegularity.radialScale (poleParameters z)^2*Cartesian.sphericalWeight z.2 ≤ capD z ∧
      capD z ≤ Cartesian.sphericalWeight z.2 := by
  let t : ℝ := PoleRegularity.radialScale (poleParameters z)^2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    nlinarith only [mul_nonneg hσ0 (sub_nonneg.mpr hσ1),hσ0,hσ1]
  have hU := capU_bounds_of_radialScale z hσ0 hσ1
  have hR : 0 < Real.sqrt (Cartesian.baseU z.2) := Real.sqrt_pos.mpr (Cartesian.baseU_pos z.2)
  have hr : 0 < Real.sqrt (capU z) := Real.sqrt_pos.mpr (capU_pos z)
  have hroot := Real.sqrt_le_sqrt hU.2
  have htU : t^2*Cartesian.baseU z.2 ≤ capU z := by
    have htt : t^2 ≤ t := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    exact (mul_le_mul_of_nonneg_right htt (Cartesian.baseU_pos z.2).le).trans hU.1
  have hroot2 : t*Real.sqrt (Cartesian.baseU z.2) ≤ Real.sqrt (capU z) := by
    apply (sq_le_sq₀ (mul_nonneg ht0 hR.le) hr.le).mp
    calc
      _ = t^2*Cartesian.baseU z.2 := by rw [mul_pow,Real.sq_sqrt (Cartesian.baseU_pos z.2).le]
      _ ≤ capU z := htU
      _ = _ := (Real.sq_sqrt (capU_pos z).le).symm
  rw [Cartesian.sphericalWeight_eq_inv_sqrt]
  change t*(1/Real.sqrt (Cartesian.baseU z.2)) ≤ t/Real.sqrt (capU z) ∧
    t/Real.sqrt (capU z) ≤ 1/Real.sqrt (Cartesian.baseU z.2)
  constructor
  · convert div_le_div_of_nonneg_left ht0 hr hroot using 1 <;> ring
  · exact (div_le_div_iff₀ hr hR).2 (by simpa only [one_mul] using hroot2)

 theorem pole_quadratic_bounds {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (hσ0 : 0 ≤ PoleRegularity.radialScale (poleParameters z))
    (hσ1 : PoleRegularity.radialScale (poleParameters z) ≤ 1) (v : Cartesian.Space p m) :
    PoleRegularity.radialScale (poleParameters z)^2*
        (Cartesian.sphericalWeight z.2*‖firstLinear p m v‖^2+
          Cartesian.axisCorrection z.2*(inner ℝ (firstLinear p m z.2) (firstLinear p m v))^2) ≤
      capD z*‖firstLinear p m v‖^2+
        capK z*(inner ℝ (firstLinear p m z.2) (firstLinear p m v))^2 ∧
    capD z*‖firstLinear p m v‖^2+
        capK z*(inner ℝ (firstLinear p m z.2) (firstLinear p m v))^2 ≤
      Cartesian.sphericalWeight z.2*‖firstLinear p m v‖^2+
        Cartesian.axisCorrection z.2*(inner ℝ (firstLinear p m z.2) (firstLinear p m v))^2 := by
  have hcs : (inner ℝ (firstLinear p m z.2) (firstLinear p m v))^2 ≤
      ‖firstLinear p m z.2‖^2*‖firstLinear p m v‖^2 := by
    simpa only [pow_two,real_inner_self_eq_norm_sq] using
      real_inner_mul_inner_self_le (firstLinear p m z.2) (firstLinear p m v)
  have h0 : Cartesian.sphericalWeight z.2+
      ‖firstLinear p m z.2‖^2*Cartesian.axisCorrection z.2=1 := by
    rw [firstLinear_norm_sq]
    simpa only [mul_comm] using Cartesian.sphericalWeight_add_correction z.2
  have h1 : capD z+‖firstLinear p m z.2‖^2*capK z=1 := by
    simpa only [capD,capK,poleParameters,Prod.snd,mul_comm] using
      PoleRegularity.jointD_add_jointK (poleParameters z)
  have ht1 : PoleRegularity.radialScale (poleParameters z)^2 ≤ 1 := by
    nlinarith only [mul_nonneg hσ0 (sub_nonneg.mpr hσ1),hσ0,hσ1]
  exact polar_quadratic_comparison (sq_nonneg _) (sq_nonneg _) hcs h0 h1
    (sq_nonneg _) ht1 (capD_bounds_of_radialScale z hσ0 hσ1).1
    (capD_bounds_of_radialScale z hσ0 hσ1).2

#print axioms polar_quadratic_comparison
#print axioms capD_bounds_of_radialScale
#print axioms pole_quadratic_bounds

end
end RicciVerification.Pointed
