module

public import RicciVerification.GrushinOriginalAngularHomeomorph
public import RicciVerification.GrushinRadialRatioBounds

/-! True Euclidean quantitative bounds for the EXACT square-ray labels.
The circle has Euclidean norm1; crossGauge remains a distinct square gauge.
The actual varying taper radius has its proved slope3. No inverse angular
or physical shell conclusion is assumed by these label estimates. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def unitSquareDirection (x : sphere (0 : CrossSpace) 1) : CrossSpace :=
    (1/crossGauge (x : CrossSpace)) • (x : CrossSpace)

 theorem unitSquareDirection_norm (x : sphere (0 : CrossSpace) 1) : ‖unitSquareDirection x‖≤2 := by
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hg : 0<crossGauge (x : CrossSpace) := crossGauge_pos_of_norm_pos (by rw [hx];norm_num)
  have hl := norm_le_two_crossGauge (x : CrossSpace)
  rw [hx] at hl
  rw [unitSquareDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hg),hx,mul_one]
  exact (div_le_iff₀ hg).2 (by linarith only [hl])

 theorem unitSquareDirection_dist_bound (x y : sphere (0 : CrossSpace) 1) :
    dist (unitSquareDirection x) (unitSquareDirection y)≤8*dist x y := by
  have hlow (p : CrossSpace) : (1/2)*‖p‖≤crossGauge p := by linarith only [norm_le_two_crossGauge p]
  have h := radialRatioRescale_difference (fun p : CrossSpace => ‖p‖) crossGauge
    (U:=1) (V:=1) (l:=1/2) (by norm_num) (by norm_num) (by norm_num) (by simp) hlow
    (fun p q => by simpa only [one_mul] using abs_norm_sub_norm_le p q)
    (fun p q => by simpa only [one_mul,dist_eq_norm] using crossGauge_difference_le_dist p q)
    (x : CrossSpace) (y : CrossSpace)
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hy : ‖(y : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using y.property
  rw [show 2*((1 : ℝ)/(1/2))+(1/(1/2))*(1/(1/2))=8 by norm_num] at h
  change dist (unitSquareDirection x) (unitSquareDirection y)≤8*dist (x : CrossSpace) (y : CrossSpace)
  simpa only [radialRatioRescale,hx,hy,unitSquareDirection,dist_eq_norm] using h

 theorem iTaperedBoundaryLabel_square_direction {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (iTaperedBoundaryLabel hη0 hη z x : CrossSpace)=iTaperedPhysicalWidth η z • unitSquareDirection x := by
  rw [iTaperedBoundaryLabel_apply,unitSquareDirection,smul_smul]
  congr 1
  ring

 theorem iTaperedBoundaryLabel_joint {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iTaperedBoundaryLabel hη0 hη z x : CrossSpace) (iTaperedBoundaryLabel hη0 hη w y : CrossSpace)≤
      4*dist x y+6*dist z w := by
  have hz := iTaperedPhysicalWidth_bounds hη z.property
  have hR0 : 0≤ iTaperedPhysicalWidth η z := hη0.le.trans hz.1
  have hR := iTaperedPhysicalWidth_abs_sub_le hη0.le hη (z : ℝ) (w : ℝ)
  change |iTaperedPhysicalWidth η z-iTaperedPhysicalWidth η w|≤3*dist z w at hR
  have hdir := unitSquareDirection_dist_bound x y
  rw [dist_eq_norm] at hdir
  have h1 := mul_le_mul hz.2 hdir (norm_nonneg _) (by norm_num : (0 : ℝ)≤3/7)
  have h2 := mul_le_mul hR (unitSquareDirection_norm y) (norm_nonneg _)
    (mul_nonneg (by norm_num : (0 : ℝ)≤3) dist_nonneg)
  rw [iTaperedBoundaryLabel_square_direction,iTaperedBoundaryLabel_square_direction,dist_eq_norm]
  rw [show iTaperedPhysicalWidth η z • unitSquareDirection x-iTaperedPhysicalWidth η w • unitSquareDirection y=
      iTaperedPhysicalWidth η z • (unitSquareDirection x-unitSquareDirection y)+
      (iTaperedPhysicalWidth η z-iTaperedPhysicalWidth η w) • unitSquareDirection y by rw [smul_sub,sub_smul];abel]
  have htri := norm_add_le (iTaperedPhysicalWidth η z • (unitSquareDirection x-unitSquareDirection y))
    ((iTaperedPhysicalWidth η z-iTaperedPhysicalWidth η w) • unitSquareDirection y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hR0] at htri
  nlinarith only [h1,h2,htri,dist_nonneg (x:=x) (y:=y)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unitSquareDirection_norm
#print axioms RicciVerification.Grushin.Wu.unitSquareDirection_dist_bound
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryLabel_square_direction
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryLabel_joint
