module

public import RicciVerification.GrushinSquareRayBounds
public import RicciVerification.GrushinOriginalTaperCoordinates

/-! Tapered boundary parameters at ORIGINAL longitudinal time7*z.
This is the source marking needed for the eventual shell height correction.
The width changes with source time, rather than being silently replaced by
an inverse physical-height parameter. Quantitative joint bounds are explicit. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem seven_mul_horizontalLevel_mem (z : HorizontalLevel) :
    7*(z : ℝ)∈Icc (0 : ℝ) 49 := by
  constructor <;> linarith only [z.property.1,z.property.2]

 theorem iTaperedSourceWidth_abs_sub_le {η : ℝ} (hη0 : 0≤η) (hη : η≤3/7) (s t : ℝ) :
    |iTaperedSourceWidth η s-iTaperedSourceWidth η t|≤(3/7)*|s-t| := by
  rw [show iTaperedSourceWidth η s-iTaperedSourceWidth η t=
      -(3/7-η)*(collarTaperWeight s-collarTaperWeight t) by unfold iTaperedSourceWidth;ring,
    abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hη)]
  calc
    _ ≤ (3/7-η)*|s-t| := mul_le_mul_of_nonneg_left (collarTaperWeight_abs_sub_le s t) (sub_nonneg.mpr hη)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hη0]) (abs_nonneg _)

 theorem iTaperedSourceWidth_middle (η : ℝ) {t : ℝ} (ht0 : 1≤t) (ht1 : t≤48) :
    iTaperedSourceWidth η t=η := by
  have hw : collarTaperWeight t=1 := min_eq_left (le_min ht0 (by linarith only [ht1]))
  rw [iTaperedSourceWidth,hw]
  ring


 def iSourceTaperedBoundaryParameter {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) : parameterCylinder :=
    squareRayCylinderParameter
      (hη0.le.trans (iTaperedSourceWidth_bounds hη (seven_mul_horizontalLevel_mem z)).1)
      (iTaperedSourceWidth_bounds hη (seven_mul_horizontalLevel_mem z)).2 z x

 theorem iSourceTaperedBoundaryParameter_cross {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    crossCoordinates (iSourceTaperedBoundaryParameter hη0 hη z x : UnitSpace)=
      iTaperedSourceWidth η (7*(z : ℝ)) • unitSquareDirection x :=
    squareRayCylinderParameter_cross _ _ z x

 theorem iSourceTaperedBoundaryParameter_height {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (iSourceTaperedBoundaryParameter hη0 hη z x : UnitSpace) 2=7*(z : ℝ) :=
    squareRayCylinderParameter_height _ _ z x

 theorem iSourceTaperedBoundaryParameter_joint {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iSourceTaperedBoundaryParameter hη0 hη z x) (iSourceTaperedBoundaryParameter hη0 hη w y)≤
      4*dist x y+13*dist z w := by
  have hz := iTaperedSourceWidth_bounds hη (seven_mul_horizontalLevel_mem z)
  have hw := iTaperedSourceWidth_bounds hη (seven_mul_horizontalLevel_mem w)
  have hd := iTaperedSourceWidth_abs_sub_le hη0.le hη (7*(z : ℝ)) (7*(w : ℝ))
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)] at hd
  have hl := scaledSquareDirection_dist_bound (s:=iTaperedSourceWidth η (7*(w : ℝ))) (hη0.le.trans hz.1) hz.2 x y
  have hp := squareRayCylinderParameter_dist (hη0.le.trans hz.1) hz.2 (hη0.le.trans hw.1) hw.2 z w x y
  change dist (iSourceTaperedBoundaryParameter hη0 hη z x) (iSourceTaperedBoundaryParameter hη0 hη w y)≤_ at hp
  change |iTaperedSourceWidth η (7*(z : ℝ))-iTaperedSourceWidth η (7*(w : ℝ))|≤(3/7)*(7*dist z w) at hd
  linarith only [hp,hl,hd]

 theorem iSourceTaperedBoundaryParameter_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    iSourceTaperedBoundaryParameter hη0 hη (horizontalLevelReflection z) x=
      parameterReflection (iSourceTaperedBoundaryParameter hη0 hη z x) := by
  apply Subtype.ext
  ext d
  fin_cases d
  · change iTaperedSourceWidth η (7*(7-(z : ℝ)))*unitSquareDirection x 0=
        iTaperedSourceWidth η (7*(z : ℝ))*unitSquareDirection x 0
    rw [show 7*(7-(z : ℝ))=49-7*(z : ℝ) by ring,iTaperedSourceWidth_reflection]
  · change iTaperedSourceWidth η (7*(7-(z : ℝ)))*unitSquareDirection x 1=
        iTaperedSourceWidth η (7*(z : ℝ))*unitSquareDirection x 1
    rw [show 7*(7-(z : ℝ))=49-7*(z : ℝ) by ring,iTaperedSourceWidth_reflection]
  · change 7*(7-(z : ℝ))=49-7*(z : ℝ)
    ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.seven_mul_horizontalLevel_mem
#print axioms RicciVerification.Grushin.Wu.iTaperedSourceWidth_abs_sub_le
#print axioms RicciVerification.Grushin.Wu.iTaperedSourceWidth_middle
#print axioms RicciVerification.Grushin.Wu.iSourceTaperedBoundaryParameter
#print axioms RicciVerification.Grushin.Wu.iSourceTaperedBoundaryParameter_cross
#print axioms RicciVerification.Grushin.Wu.iSourceTaperedBoundaryParameter_height
#print axioms RicciVerification.Grushin.Wu.iSourceTaperedBoundaryParameter_joint
#print axioms RicciVerification.Grushin.Wu.iSourceTaperedBoundaryParameter_reflection
