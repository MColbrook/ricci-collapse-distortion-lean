module

public import RicciVerification.GrushinShellCapRadial

/-! Both ENTIRE closed cap annuli agree with the original square source
coordinates. The actual height change and angular contraction are fixed
there, the actual radial profile is linear in the original square radius,
and undoing the ambient auxiliary fixes the resulting parent-frontier
points. No identity throughout an end stub or filled cap disk is claimed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellHeightTotalHomeomorph iShellAngularTotalHomeomorph
  iShellRadialBundleHomeomorph iShellCenteredMarkedHomeomorph iShellMarkedPhysicalPoint
  iShellOriginalTargetHomeomorph iShellAuxiliaryAmbient originalHorizontalPoint

 theorem iShellHeightTotalHomeomorph_cap {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) (z : HorizontalLevel)
    (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    iShellHeightTotalHomeomorph hη0 hη (a,z)=(a,z) := by
  rcases hz with h | h
  · have he : z=(⟨0,by norm_num⟩ : HorizontalLevel) := Subtype.ext h
    rw [he]
    exact iShellHeightTotalHomeomorph_zero hη0 hη a
  · have he : z=(⟨7,by norm_num⟩ : HorizontalLevel) := Subtype.ext h
    rw [he]
    exact iShellHeightTotalHomeomorph_top hη0 hη a

 theorem iShellCenteredMarkedHomeomorph_cap (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    (iShellCenteredMarkedHomeomorph ((s,θ),z) : CrossSpace×HorizontalLevel)=
      (iShellSourceSquarePoint s θ,z) := by
  unfold iShellCenteredMarkedHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,
    iShellHeightTotalHomeomorph_cap iShellTaperChoice.1
      (iSmallTaperWidth_le_original iShellTaperChoice.2.1) (s,θ) z hz,
    iShellAngularTotalHomeomorph_stub iShellTaperChoice.1 iShellTaperChoice.2.1 s z θ (iShellCap_isStub z hz),
    iShellRadialBundleHomeomorph_apply,iShellCenteredRadialPoint_cap s z θ hz]

 theorem iShellMarkedPhysicalPoint_cap (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    iShellMarkedPhysicalPoint ((s,θ),z)=iShellSourceSquareCylinderPoint ((s,θ),z) := by
  unfold iShellMarkedPhysicalPoint
  rw [iShellCenteredMarkedHomeomorph_cap s z θ hz]
  dsimp only
  rw [iShellCap_axis_zero z hz,add_zero]
  rfl

 theorem iShellSourceSquareCylinderPoint_cap_frontier (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    iShellSourceSquareCylinderPoint ((s,θ),z)∈frontier iBlock := by
  have hmem : iShellSourceSquarePoint s θ∈referenceSectionRectangle 3 3 0 := by
    apply (referenceSquare_mem_iff _).mpr
    rw [iShellSourceSquarePoint_gauge]
    exact (iShellSourceSquareRadius_bounds s).2
  have hparent : iShellSourceSquareCylinderPoint ((s,θ),z)∈iBlock := by
    change iShellSourceSquarePoint s θ 0∈Icc (-3 : ℝ) 3 ∧ iShellSourceSquarePoint s θ 1∈Icc (-3 : ℝ) 3 ∧ (z : ℝ)∈Icc (0 : ℝ) 7
    exact ⟨abs_le.mp hmem.1,abs_le.mp (by simpa only [sub_zero] using hmem.2),z.property⟩
  refine ⟨subset_closure hparent,?_⟩
  rcases hz with h | h
  · exact not_interior_iBlock_of_height_le_zero (by change (z : ℝ)≤0;rw [h])
  · exact not_interior_iBlock_of_height_ge_seven (by change 7≤(z : ℝ);rw [h])

 theorem iShellOriginalTargetHomeomorph_cap (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    (iShellOriginalTargetHomeomorph ((s,θ),z) : UnitSpace)=iShellSourceSquareCylinderPoint ((s,θ),z) := by
  rw [iShellOriginalTargetHomeomorph_apply,iShellMarkedPhysicalPoint_cap s z θ hz]
  have h := iShellAuxiliaryAmbient_fix_parent_frontier
    (iShellSourceSquareCylinderPoint ((s,θ),z)) (iShellSourceSquareCylinderPoint_cap_frontier s z θ hz)
  have he := congrArg iShellAuxiliaryAmbient.symm h
  rw [Homeomorph.symm_apply_apply] at he
  exact he.symm

 theorem iFiniteSquareShellHomeomorph_cap (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    (iFiniteSquareShellHomeomorph (iShellSourceSquareCylinderHomeomorph ((s,θ),z)) : UnitSpace)=
      (iShellSourceSquareCylinderHomeomorph ((s,θ),z) : UnitSpace) := by
  rw [iFiniteSquareShellHomeomorph_parameter_apply,iShellOriginalTargetHomeomorph_cap s z θ hz,
    iShellSourceSquareCylinderHomeomorph_apply]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_cap
#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph_cap
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_cap
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_cap_frontier
#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph_cap
#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_cap
