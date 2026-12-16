module

public import RicciVerification.GrushinShellClosedPhysicalHomeomorph
public import RicciVerification.GrushinCollarContainment
public import RicciVerification.GrushinAmbientContractionBounds

/-! The ACTUAL ordered auxiliary ambient homeomorphism H99 after C_eps.
Its inverse is C_eps inverse AFTER H99 inverse. Exact core/parent images
and canonical image-of-difference/closure identities identify the original
closed target shell with the literal auxiliary shell. Both maps fix the
ENTIRE parent frontier, by their actual supports and collar boundary data. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iTaperedPhysicalAmbient iOriginalHeightHomeomorph

 def iShellAuxiliaryAmbient : UnitSpace≃ₜUnitSpace :=
    (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2).trans
      (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num))

 theorem iShellAuxiliaryAmbient_apply (q : UnitSpace) :
    iShellAuxiliaryAmbient q=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 q) := rfl

 theorem iShellAuxiliaryAmbient_symm_apply (q : UnitSpace) :
    iShellAuxiliaryAmbient.symm q=
      (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2).symm
        ((iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)).symm q) := rfl

 theorem iShellAuxiliaryAmbient_image (S : Set UnitSpace) :
    iShellAuxiliaryAmbient '' S=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) ''
        (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 '' S) := by
  change (fun q : UnitSpace => iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 q)) '' S=_
  exact (Set.image_image _ _ S).symm

 theorem iShellTaperAmbient_image_parent :
    iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 '' iBlock=iBlock := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (iTaperedPhysicalAmbient_mem_parent_iff iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 q).mpr hq
  · intro hp
    refine ⟨(iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2).symm p,?_,
      Homeomorph.apply_symm_apply _ p⟩
    apply (iTaperedPhysicalAmbient_mem_parent_iff iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 _).mp
    rw [Homeomorph.apply_symm_apply]
    exact hp

 theorem iShellAuxiliaryAmbient_image_core :
    iShellAuxiliaryAmbient '' iThickCore=
      iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 := by
  rw [iShellAuxiliaryAmbient_image]
  rfl

 theorem iShellAuxiliaryAmbient_image_parent : iShellAuxiliaryAmbient '' iBlock=iBlock := by
  rw [iShellAuxiliaryAmbient_image,iShellTaperAmbient_image_parent,iOriginalHeightHomeomorph_image_parent]

 theorem iShellTaperAmbient_fix_parent_frontier (q : UnitSpace) (hq : q∈frontier iBlock) :
    iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 q=q := by
  classical
  by_cases hs : q∈iCollarCore
  · have hf : q∈frontier iCollarCore :=
      ⟨subset_closure hs,fun hi => hq.2 (interior_mono iCollarCore_subset_parent hi)⟩
    exact (iTaperedPhysicalAmbient_apply_on_core iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 ⟨q,hs⟩).trans
      (iTaperedCoreHomeomorph_fix_frontier iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 ⟨q,hs⟩ hf)
  · exact iTaperedPhysicalAmbient_eq_outside iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 hs

 theorem iShellAuxiliaryAmbient_fix_parent_frontier (q : UnitSpace) (hq : q∈frontier iBlock) :
    iShellAuxiliaryAmbient q=q := by
  rw [iShellAuxiliaryAmbient_apply,iShellTaperAmbient_fix_parent_frontier q hq]
  exact iOriginalHeightHomeomorph_fixed (δ:=99/100) (by norm_num) (by norm_num) hq.2

 theorem iShellAuxiliaryAmbient_image_closedComplement :
    iShellAuxiliaryAmbient '' closure (iBlock\iThickCore)=
      closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) := by
  rw [Homeomorph.image_closure,Set.image_sdiff iShellAuxiliaryAmbient.injective,
    iShellAuxiliaryAmbient_image_parent,iShellAuxiliaryAmbient_image_core]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_apply
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_symm_apply
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_image
#print axioms RicciVerification.Grushin.Wu.iShellTaperAmbient_image_parent
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_image_core
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_image_parent
#print axioms RicciVerification.Grushin.Wu.iShellTaperAmbient_fix_parent_frontier
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_fix_parent_frontier
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_image_closedComplement
