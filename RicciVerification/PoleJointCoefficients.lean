module

public import RicciVerification.RadialSquareCoefficients
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth Cartesian coefficients of the sine-capped polar block.

The parameter `t` is inverse meridian radius. Coefficients depend on the
square of the Cartesian radius, with the entire extensions from
`RadialSquareCoefficients`. Their smoothness includes `t=0` and the polar
axis. This file does not yet identify a chart pullback, prove a distance
limit, or assert positivity outside the genuine polar chart domain. -/
@[expose] public section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.PoleRegularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

 def argument (q : ℝ × E) : ℝ := q.1^2 * ‖q.2‖^2
 def radialScale (q : ℝ × E) : ℝ := sigma (argument q)
 def jointU (q : ℝ × E) : ℝ := 1+‖q.2‖^2 * radialScale q^2
 def jointD (q : ℝ × E) : ℝ := radialScale q^2/Real.sqrt (jointU q)
 def jointK (q : ℝ × E) : ℝ :=
    radialScale q^2/(Real.sqrt (jointU q)*(1+Real.sqrt (jointU q))) +
      q.1^2*rho (argument q)/Real.sqrt (jointU q)

 theorem jointU_pos (q : ℝ × E) : 0 < jointU q := by
  dsimp [jointU]
  positivity

 theorem contDiff_argument : ContDiff ℝ ∞ (@argument E _) :=
  (contDiff_fst.pow 2).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)

 theorem contDiff_radialScale : ContDiff ℝ ∞ (@radialScale E _) :=
  contDiff_sigma.comp contDiff_argument

 theorem contDiff_jointU : ContDiff ℝ ∞ (@jointU E _) :=
  contDiff_const.add (((contDiff_norm_sq ℝ).comp contDiff_snd).mul
    (contDiff_radialScale.pow 2))

 theorem contDiff_jointD : ContDiff ℝ ∞ (@jointD E _) :=
  (contDiff_radialScale.pow 2).div
    (contDiff_jointU.sqrt (fun q => (jointU_pos q).ne'))
    (fun q => (Real.sqrt_pos.mpr (jointU_pos q)).ne')

 theorem contDiff_jointK : ContDiff ℝ ∞ (@jointK E _) := by
  have hr : ContDiff ℝ ∞ (fun q : ℝ × E => Real.sqrt (jointU q)) :=
    contDiff_jointU.sqrt (fun q => (jointU_pos q).ne')
  have hr0 : ∀ q : ℝ × E, Real.sqrt (jointU q) ≠ 0 :=
    fun q => (Real.sqrt_pos.mpr (jointU_pos q)).ne'
  exact ((contDiff_radialScale.pow 2).div
    (hr.mul (contDiff_const.add hr))
    (fun q => mul_ne_zero (hr0 q) (by positivity))).add
    (((contDiff_fst.pow 2).mul (contDiff_rho.comp contDiff_argument)).div hr hr0)

 theorem jointD_add_jointK (q : ℝ × E) :
    jointD q+jointK q*‖q.2‖^2 = 1 := by
  let R := Real.sqrt (jointU q)
  have hR : 0 < R := Real.sqrt_pos.mpr (jointU_pos q)
  have hR1 : 0 < 1+R := by linarith
  have hR2 : R^2 = 1+‖q.2‖^2*radialScale q^2 :=
    Real.sq_sqrt (jointU_pos q).le
  have hs : radialScale q^2+q.1^2*‖q.2‖^2*rho (argument q) = 1 := by
    have h := mul_rho (argument q)
    dsimp [argument, radialScale] at h ⊢
    linarith
  change radialScale q^2/R+
    (radialScale q^2/(R*(1+R))+q.1^2*rho (argument q)/R)*‖q.2‖^2 = 1
  field_simp [hR.ne',hR1.ne']
  nlinarith [mul_nonneg hR.le (sq_nonneg (radialScale q)),
    congrArg (fun z : ℝ => z*R) hs]

 theorem jointD_zero (x : E) : jointD (0,x) = 1/Real.sqrt (1+‖x‖^2) := by
  simp [jointD,jointU,radialScale,argument]

 theorem jointK_zero (x : E) :
    jointK (0,x) = 1/(Real.sqrt (1+‖x‖^2)*(1+Real.sqrt (1+‖x‖^2))) := by
  simp [jointK,jointU,radialScale,argument]

 theorem radialScale_eq_sinc (q : ℝ × E) :
    radialScale q = Real.sinc (q.1*‖q.2‖) := by
  have h : argument q = (q.1*‖q.2‖)^2 := by dsimp [argument]; ring
  rw [radialScale,h,sigma_sq]

#print axioms contDiff_jointD
#print axioms contDiff_jointK
#print axioms jointD_add_jointK
#print axioms jointD_zero
#print axioms jointK_zero

end
end RicciVerification.PoleRegularity
