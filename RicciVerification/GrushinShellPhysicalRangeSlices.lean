module

public import RicciVerification.GrushinShellPhysicalBounds
public import RicciVerification.GrushinPhysicalTaperSlices

/-! Identify the actual physical map's ENTIRE range fibre by fibre, using
the genuine centered homeomorphism and injective uncentering. The tube
comparison is with the literal H99(C_eps(original core)), not an assumed
radial model. The relative closed-complement equality still needs density. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint iShellCenteredMarkedHomeomorph iShellMarkedPhysicalPoint

 theorem iShellUncenterPoint_injective : Function.Injective iShellUncenterPoint := by
  have h : AntilipschitzWith (280000001 : NNReal) iShellUncenterPoint :=
    AntilipschitzWith.of_le_mul_dist iShellUncenterPoint_lower
  exact h.injective

 theorem iShellUncenterPoint_mem_iBlock_iff (z : HorizontalLevel) (u : CrossSpace) :
    iShellUncenterPoint (u,z)∈iBlock ↔ u∈iCenteredParentSection z := by
  change ((u+originalHorizontalPoint zeroLabelParameter z) 0∈Icc (-3 : ℝ) 3 ∧
      (u+originalHorizontalPoint zeroLabelParameter z) 1∈Icc (-3 : ℝ) 3 ∧ (z : ℝ)∈Icc (0 : ℝ) 7) ↔
    (|(u+originalHorizontalPoint zeroLabelParameter z) 0|≤3 ∧
      |(u+originalHorizontalPoint zeroLabelParameter z) 1-0|≤3)
  rw [sub_zero]
  constructor
  · intro h
    exact ⟨abs_le.mpr h.1,abs_le.mpr h.2.1⟩
  · intro h
    exact ⟨abs_le.mp h.1,abs_le.mp h.2,z.property⟩

 theorem iShellUncenterPoint_mem_actual_tube_iff (z : HorizontalLevel) (u : CrossSpace) :
    u∈iTaperedCenteredSection iShellTaperWidth z ↔
      iShellUncenterPoint (u,z)∈iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 := by
  have h := iTaperedCenteredSection_actual_slice_iff iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 z u
  simpa only [iShellTaperEpsilon_normalization,iShellUncenterPoint] using h

 theorem iShellMarkedPhysicalPoint_range_slice_iff (z : HorizontalLevel) (u : CrossSpace) :
    iShellUncenterPoint (u,z)∈range iShellMarkedPhysicalPoint ↔ u∈iShellCenteredSlice z := by
  constructor
  · rintro ⟨a,ha⟩
    have he : (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)=(u,z) :=
      iShellUncenterPoint_injective (by rw [←iShellMarkedPhysicalPoint_uncenter,ha])
    have hm := (iShellCenteredMarkedHomeomorph a).property
    rwa [he] at hm
  · intro hu
    let q : iShellCenteredBundle := ⟨(u,z),hu⟩
    refine ⟨iShellCenteredMarkedHomeomorph.symm q,?_⟩
    rw [iShellMarkedPhysicalPoint_uncenter]
    have he := congrArg (fun b : iShellCenteredBundle => (b : CrossSpace×HorizontalLevel))
      (iShellCenteredMarkedHomeomorph.apply_symm_apply q)
    rw [he]

 theorem iShellActualComplement_subset_physicalRange :
    iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2⊆
      range iShellMarkedPhysicalPoint := by
  intro p hp
  let z : HorizontalLevel := ⟨p 2,hp.1.2.2⟩
  let u : CrossSpace := crossCoordinates p-originalHorizontalPoint zeroLabelParameter z
  have he : iShellUncenterPoint (u,z)=p := by
    change joinCrossHeight ((crossCoordinates p-originalHorizontalPoint zeroLabelParameter z)+
      originalHorizontalPoint zeroLabelParameter z) (p 2)=p
    rw [sub_add_cancel]
    exact joinCrossHeight_crossCoordinates p
  have hparent : u∈iCenteredParentSection z :=
    (iShellUncenterPoint_mem_iBlock_iff z u).mp (by rw [he];exact hp.1)
  have hnot : u∉iTaperedCenteredSection iShellTaperWidth z := by
    intro hu
    have ht := (iShellUncenterPoint_mem_actual_tube_iff z u).mp hu
    rw [he] at ht
    exact hp.2 ht
  have hslice : u∈iShellCenteredSlice z := ⟨hparent,fun hi => hnot (interior_subset hi)⟩
  have hr := (iShellMarkedPhysicalPoint_range_slice_iff z u).mpr hslice
  rwa [he] at hr

 theorem iShellPhysicalRange_subset_iBlock : range iShellMarkedPhysicalPoint⊆iBlock := by
  rintro p ⟨a,rfl⟩
  rw [iShellMarkedPhysicalPoint_uncenter]
  exact (iShellUncenterPoint_mem_iBlock_iff (iShellCenteredMarkedHomeomorph a).val.2
    (iShellCenteredMarkedHomeomorph a).val.1).mpr (iShellCenteredMarkedHomeomorph a).property.1

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_injective
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_mem_iBlock_iff
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_mem_actual_tube_iff
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_range_slice_iff
#print axioms RicciVerification.Grushin.Wu.iShellActualComplement_subset_physicalRange
#print axioms RicciVerification.Grushin.Wu.iShellPhysicalRange_subset_iBlock
