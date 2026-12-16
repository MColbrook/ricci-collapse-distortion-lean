module

public import RicciVerification.GrushinSourceBoundaryLevel

/-! Pointwise SAME-LABEL evaluation of the ACTUAL original taper on a
marked source square boundary at ORIGINAL longitudinal time7*z. This pays
more than image-set equality. The complete annulus's separate pi/4 corner
rotation must still be retained when assembling the final marked shell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iOriginalTaperNormalizedWidth_pos {ε : ℝ} (hε : 0<ε) : 0<(25/24)*ε :=
    mul_pos (by norm_num) hε

 theorem iOriginalTaperNormalizedWidth_le_original {ε : ℝ} (hεi : ε≤collarInnerRadius) :
    (25/24)*ε≤3/7 := by
  norm_num only [collarInnerRadius] at hεi
  linarith only [hεi]

 theorem iOriginalTaperedParameter_cross {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) :
    crossCoordinates (iOriginalTaperedParameter hε hεi q : UnitSpace)=
      iOriginalTaperScale ε ((q : UnitSpace) 2) • crossCoordinates (q : UnitSpace) := by
  ext d
  fin_cases d <;> rfl

 theorem iSourceTaperedBoundaryParameter_from_original_taper {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iOriginalTaperedParameter hε hεi (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ)=
      iSourceTaperedBoundaryParameter (iOriginalTaperNormalizedWidth_pos hε)
        (iOriginalTaperNormalizedWidth_le_original hεi) z θ := by
  let p : parameterCylinder := squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ
  let q : parameterCylinder := iOriginalTaperedParameter hε hεi p
  let q' : parameterCylinder := iSourceTaperedBoundaryParameter (iOriginalTaperNormalizedWidth_pos hε)
    (iOriginalTaperNormalizedWidth_le_original hεi) z θ
  have hc : crossCoordinates (q : UnitSpace)=crossCoordinates (q' : UnitSpace) := by
    dsimp only [q,q']
    rw [iOriginalTaperedParameter_cross]
    dsimp only [p]
    rw [squareRayCylinderParameter_height,squareRayCylinderParameter_cross,smul_smul,
      iOriginalTaperScale_sourceWidth,iSourceTaperedBoundaryParameter_cross]
  have ht : (q : UnitSpace) 2=(q' : UnitSpace) 2 := by
    dsimp only [q,q',p]
    rw [iOriginalTaperedParameter_height,squareRayCylinderParameter_height,iSourceTaperedBoundaryParameter_height]
  change q=q'
  apply Subtype.ext
  calc
    (q : UnitSpace)=joinCrossHeight (crossCoordinates (q : UnitSpace)) ((q : UnitSpace) 2) :=
      (joinCrossHeight_crossCoordinates _).symm
    _ = joinCrossHeight (crossCoordinates (q' : UnitSpace)) ((q' : UnitSpace) 2) := by rw [hc,ht]
    _ = (q' : UnitSpace) := joinCrossHeight_crossCoordinates _

 theorem iOriginalBoundaryMark_after_taper {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iTaperedPhysicalAmbient hε hεi
      (iClosedStripSystem.gluedHomeomorph (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace)=
      (iClosedStripSystem.gluedHomeomorph (iSourceTaperedBoundaryParameter (iOriginalTaperNormalizedWidth_pos hε)
        (iOriginalTaperNormalizedWidth_le_original hεi) z θ) : UnitSpace) := by
  rw [iTaperedPhysicalAmbient_original_core,iSourceTaperedBoundaryParameter_from_original_taper]

 theorem iOriginalBoundaryMark_mixed_height {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iTaperedPhysicalAmbient hε hεi
        (iClosedStripSystem.gluedHomeomorph (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace)) 2=
      iSourceBoundaryHeight (iOriginalTaperNormalizedWidth_pos hε) (iOriginalTaperNormalizedWidth_le_original hεi) z θ := by
  rw [iOriginalBoundaryMark_after_taper]
  rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalTaperNormalizedWidth_pos
#print axioms RicciVerification.Grushin.Wu.iOriginalTaperNormalizedWidth_le_original
#print axioms RicciVerification.Grushin.Wu.iOriginalTaperedParameter_cross
#print axioms RicciVerification.Grushin.Wu.iSourceTaperedBoundaryParameter_from_original_taper
#print axioms RicciVerification.Grushin.Wu.iOriginalBoundaryMark_after_taper
#print axioms RicciVerification.Grushin.Wu.iOriginalBoundaryMark_mixed_height
