module

public import RicciVerification.GrushinMarkedRoundSourceCoordinates

/-! Exact inner marking of the finite ORIGINAL round-annulus map. The
full pi/4 corner-rotated angle is retained. Original round source height
z/7 produces ORIGINAL strip time7z=49(z/7), not an assumed physical height.
Only the finite straight building block is established here. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] markedStraightAnnulusHomeomorph iShellSourceSquareCylinderHomeomorph
  iFiniteSquareShellHomeomorph iShellOriginalTargetHomeomorph iFiniteRoundShellHomeomorph

 def iRoundShellSourceParameter
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) : roundAnnulusCylinder :=
    ⟨iRoundShellSourcePoint a,iRoundShellSourcePoint_mem a⟩

 theorem iRoundShellSourceParameter_marked_image
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    markedStraightAnnulusHomeomorph (iRoundShellSourceParameter a)=
      iShellSourceSquareCylinderHomeomorph ((a.1.1,iRoundShellCornerDirection a.1.2),a.2) := by
  apply Subtype.ext
  rw [markedStraightAnnulusHomeomorph_apply,iShellSourceSquareCylinderHomeomorph_apply]
  exact iRoundShellSourcePoint_marked_image a

 theorem iFiniteRoundShellHomeomorph_parameter_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iFiniteRoundShellHomeomorph (iRoundShellSourceParameter a)=
      iShellOriginalTargetHomeomorph ((a.1.1,iRoundShellCornerDirection a.1.2),a.2) := by
  rw [iFiniteRoundShellHomeomorph_apply,iRoundShellSourceParameter_marked_image,
    iFiniteSquareShellHomeomorph_parameter_apply]

 theorem iRoundShellSourcePoint_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iRoundShellSourcePoint ((⟨0,by norm_num⟩,θ),z)=
      joinCrossHeight ((1/49 : ℝ) • (θ : CrossSpace)) ((z : ℝ)/7) := by
  unfold iRoundShellSourcePoint iRoundShellRadius
  norm_num

 theorem iFiniteRoundShellHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iFiniteRoundShellHomeomorph (iRoundShellSourceParameter ((⟨0,by norm_num⟩,θ),z)) : UnitSpace)=
      (iClosedStripSystem.gluedHomeomorph
        (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z (iRoundShellCornerDirection θ)) : UnitSpace) := by
  rw [iFiniteRoundShellHomeomorph_parameter_apply,iShellOriginalTargetHomeomorph_inner]

 theorem iRoundShellSourceInner_original_time (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z (iRoundShellCornerDirection θ) : UnitSpace) 2=
      49*iRoundShellSourcePoint ((⟨0,by norm_num⟩,θ),z) 2 := by
  rw [squareRayCylinderParameter_height,iRoundShellSourcePoint_inner]
  change 7*(z : ℝ)=49*((z : ℝ)/7)
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iRoundShellSourceParameter
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourceParameter_marked_image
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_parameter_apply
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourcePoint_inner
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourceInner_original_time
