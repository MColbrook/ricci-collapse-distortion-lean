module

public import RicciVerification.GrushinOriginalBoundaryTaperMarking

/-! Pointwise SAME-LABEL identification of the original tapered and mixed
boundary with the actual horizontal angular boundary at its TRUE physical
height. The actual inverse fibre chart is cancelled; no affine treatment
of the nonlinear height map, set-image shortcut or commuting assumption
is used. The complete annulus's separate corner rotation remains external. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iTaperedBoundaryLabel iTaperedSquareSphereHomeomorph iOriginalHeightHomeomorph

 theorem horizontalSourceAt_eq_of_cross {p q : parameterCylinder}
    (hc : crossCoordinates (p : UnitSpace)=crossCoordinates (q : UnitSpace)) (z : HorizontalLevel) :
    horizontalSourceAt p z=horizontalSourceAt q z := by
  apply Subtype.ext
  ext d
  fin_cases d
  · exact congrArg (fun x : CrossSpace => x 0) hc
  · exact congrArg (fun x : CrossSpace => x 1) hc
  · rfl

 theorem originalHorizontalPoint_eq_of_cross {p q : parameterCylinder}
    (hc : crossCoordinates (p : UnitSpace)=crossCoordinates (q : UnitSpace)) (z : HorizontalLevel) :
    originalHorizontalPoint p z=originalHorizontalPoint q z := by
  unfold originalHorizontalPoint
  rw [horizontalSourceAt_eq_of_cross hc z]

 theorem horizontalSourceAt_mixed_height (q : parameterCylinder) (z : HorizontalLevel)
    (hz : (z : ℝ)=iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q) :
    horizontalSourceAt q z=iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num) q := by
  rw [iMixedFibreChart_apply]
  apply Subtype.ext
  ext d
  fin_cases d
  · rfl
  · rfl
  · change 7*(z : ℝ)=7*iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q
    rw [hz]

 theorem originalHorizontalPoint_lift_at_mixed_height (q : parameterCylinder) (z : HorizontalLevel)
    (hz : (z : ℝ)=iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q) :
    joinCrossHeight (originalHorizontalPoint q z) (z : ℝ)=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  rw [originalHorizontalPoint_lift,horizontalSourceAt_mixed_height q z hz]
  unfold iHorizontalTubeChart
  rw [Homeomorph.symm_apply_apply]

 theorem iSourceBoundaryLevel_width {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iTaperedSourceWidth η (7*(z : ℝ))=
      iTaperedPhysicalWidth η (iSourceBoundaryLevel hη0 hη z θ : ℝ) := by
  have h := iTaperedSourceWidth_eq_physicalWidth η (iSourceTaperedBoundaryParameter hη0 hη z θ)
  rw [iSourceTaperedBoundaryParameter_height] at h
  exact h

 theorem iTaperedBoundaryPoint_at_source_level {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iTaperedBoundaryPoint hη0 hη (iSourceBoundaryLevel hη0 hη z θ) θ+
      originalHorizontalPoint zeroLabelParameter (iSourceBoundaryLevel hη0 hη z θ)=
      originalHorizontalPoint (iSourceTaperedBoundaryParameter hη0 hη z θ) (iSourceBoundaryLevel hη0 hη z θ) := by
  let w : HorizontalLevel := iSourceBoundaryLevel hη0 hη z θ
  have hc : crossCoordinates
      (horizontalSquareParameter (iTaperedPhysicalWidth_bounds hη w.property).2
        (iTaperedBoundaryLabel hη0 hη w θ) : UnitSpace)=
      crossCoordinates (iSourceTaperedBoundaryParameter hη0 hη z θ : UnitSpace) := by
    rw [horizontalSquareParameter_cross,iTaperedBoundaryLabel_square_direction,
      iSourceTaperedBoundaryParameter_cross,iSourceBoundaryLevel_width]
  change iTaperedBoundaryPoint hη0 hη w θ+originalHorizontalPoint zeroLabelParameter w=
    originalHorizontalPoint (iSourceTaperedBoundaryParameter hη0 hη z θ) w
  unfold iTaperedBoundaryPoint horizontalSquarePoint
  rw [sub_add_cancel]
  exact originalHorizontalPoint_eq_of_cross hc w

 theorem iSourceBoundaryPoint_lift {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    joinCrossHeight
      (iTaperedBoundaryPoint hη0 hη (iSourceBoundaryLevel hη0 hη z θ) θ+
        originalHorizontalPoint zeroLabelParameter (iSourceBoundaryLevel hη0 hη z θ))
      (iSourceBoundaryLevel hη0 hη z θ : ℝ)=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iClosedStripSystem.gluedHomeomorph (iSourceTaperedBoundaryParameter hη0 hη z θ) : UnitSpace) := by
  rw [iTaperedBoundaryPoint_at_source_level]
  exact originalHorizontalPoint_lift_at_mixed_height (iSourceTaperedBoundaryParameter hη0 hη z θ)
    (iSourceBoundaryLevel hη0 hη z θ) rfl

 theorem iOriginalBoundaryMark_physical_point {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    let hη0 := iOriginalTaperNormalizedWidth_pos hε
    let hη := iOriginalTaperNormalizedWidth_le_original hεi
    let w := iSourceBoundaryLevel hη0 hη z θ
    joinCrossHeight (iTaperedBoundaryPoint hη0 hη w θ+originalHorizontalPoint zeroLabelParameter w) (w : ℝ)=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iTaperedPhysicalAmbient hε hεi
          (iClosedStripSystem.gluedHomeomorph (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace)) := by
  dsimp only
  rw [iOriginalBoundaryMark_after_taper]
  exact iSourceBoundaryPoint_lift (iOriginalTaperNormalizedWidth_pos hε)
    (iOriginalTaperNormalizedWidth_le_original hεi) z θ

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_eq_of_cross
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_eq_of_cross
#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_mixed_height
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_lift_at_mixed_height
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_width
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint_at_source_level
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryPoint_lift
#print axioms RicciVerification.Grushin.Wu.iOriginalBoundaryMark_physical_point
