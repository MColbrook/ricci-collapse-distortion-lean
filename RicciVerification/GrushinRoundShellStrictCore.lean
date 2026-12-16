module

public import RicciVerification.GrushinRoundSourcePolar
public import RicciVerification.GrushinRoundEntryShellGeometry

/-! Finite shell points at radius STRICTLY above1/49 lie outside the
ENTIRE CLOSED original core. This transports the proved physical radial
strictness through the actual auxiliary ambient inverse and marked L
transfer. No ambient interior preservation of a subset map is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellAuxiliaryAmbient iShellOriginalTargetHomeomorph
  iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph lOriginalShellTransferHomeomorph
  iShellCenteredRadialPoint iShellInterpolatedLevel iRelativeAngularContraction originalHorizontalPoint

 theorem iShellMarkedPhysicalPoint_positive_mem_complement
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)
    (hs : 0<(a.1.1 : ℝ)) :
    iShellMarkedPhysicalPoint a∈iBlock\iActualTaperedDeformedTube
      iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 := by
  unfold iShellMarkedPhysicalPoint
  rw [iShellCenteredMarkedHomeomorph_apply]
  dsimp only
  let z : HorizontalLevel := iShellInterpolatedLevel iShellTaperChoice.1
    (iSmallTaperWidth_le_original iShellTaperChoice.2.1) a.1.1 a.2 a.1.2
  let θ := iRelativeAngularContraction iShellTaperChoice.1 iShellTaperChoice.2.1 a.1.1 z a.1.2
  change iShellUncenterPoint (iShellCenteredRadialPoint a.1.1 z θ,z)∈_
  exact iShellPositiveRadialPoint_mem_complement a.1.1 z θ hs

 theorem iShellOriginalTargetHomeomorph_positive_not_core
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)
    (hs : 0<(a.1.1 : ℝ)) : (iShellOriginalTargetHomeomorph a : UnitSpace)∉iThickCore := by
  intro hcore
  have himage : iShellAuxiliaryAmbient (iShellOriginalTargetHomeomorph a : UnitSpace)∈
      iShellAuxiliaryAmbient '' iThickCore := ⟨_,hcore,rfl⟩
  rw [iShellAuxiliaryAmbient_image_core,iShellOriginalTargetHomeomorph_apply,
    Homeomorph.apply_symm_apply] at himage
  exact (iShellMarkedPhysicalPoint_positive_mem_complement a hs).2 himage

 theorem iFiniteRoundShellHomeomorph_not_core_of_radius_strict (q : roundAnnulusCylinder)
    (hr : (1/49 : ℝ)<‖crossCoordinates (q : UnitSpace)‖) :
    (iFiniteRoundShellHomeomorph q : UnitSpace)∉iThickCore := by
  obtain ⟨a,rfl⟩ := iRoundShellSourceParameter_surjective q
  have hn := iRoundShellSourceParameter_cross_norm a
  rw [hn] at hr
  have hs : 0<(a.1.1 : ℝ) := by
    unfold iRoundShellRadius at hr
    linarith only [hr]
  rw [iFiniteRoundShellHomeomorph_parameter_apply]
  exact iShellOriginalTargetHomeomorph_positive_not_core _ hs

 theorem lFiniteRoundShellHomeomorph_not_core_of_radius_strict (q : roundAnnulusCylinder)
    (hr : (1/49 : ℝ)<‖crossCoordinates (q : UnitSpace)‖) :
    (lFiniteRoundShellHomeomorph q : UnitSpace)∉lThickCore := by
  intro hcore
  rw [lFiniteRoundShellHomeomorph_apply,lOriginalShellTransferHomeomorph_apply] at hcore
  have hi := (lMarkedParentHomeomorph_core_iff
    (iParentClosedShellConversion.symm (iFiniteRoundShellHomeomorph q)).val).mpr hcore
  exact iFiniteRoundShellHomeomorph_not_core_of_radius_strict q hr hi

 theorem roundPrototypeShell_core_preimage_radius (k : Bool) (q : roundAnnulusCylinder)
    (hq : roundPrototypeShell k q∈roundPrototypeThickCore k) :
    ‖crossCoordinates (q : UnitSpace)‖=(1/49 : ℝ) := by
  apply le_antisymm ?_ q.property.1.1
  by_contra! hr
  cases k
  · exact iFiniteRoundShellHomeomorph_not_core_of_radius_strict q hr hq
  · exact lFiniteRoundShellHomeomorph_not_core_of_radius_strict q hr hq

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_positive_mem_complement
#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph_positive_not_core
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_not_core_of_radius_strict
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_not_core_of_radius_strict
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_core_preimage_radius
