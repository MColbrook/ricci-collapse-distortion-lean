module

public import RicciVerification.GrushinShellOriginalTargetHomeomorph

/-! The ORIGINAL target map fixes its whole outer marked boundary. A
continuous fixed-height section pulls any hypothetical parent-interior
neighbourhood back to a slice-interior neighbourhood, contradicting the
actual slice frontier. Thus the relevant physical points really lie on
the entire parent frontier, where the actual auxiliary map is fixed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint iShellOriginalTargetHomeomorph iShellAuxiliaryAmbient

 theorem iShellUncenterPoint_parent_frontier (z : HorizontalLevel) (p : CrossSpace)
    (hp : p∈frontier (iCenteredParentSection z)) :
    iShellUncenterPoint (p,z)∈frontier iBlock := by
  have hm : p∈iCenteredParentSection z := (iCenteredParentSection_isClosed z).closure_subset hp.1
  have hq := (iShellUncenterPoint_mem_iBlock_iff z p).mpr hm
  have hg : Continuous (fun u : CrossSpace => (u,z)) := continuous_id.prodMk continuous_const
  have hf : Continuous (fun u : CrossSpace => iShellUncenterPoint (u,z)) := by
    simpa only [Function.comp_def] using iShellUncenterPoint_lipschitz.continuous.comp hg
  let S : Set CrossSpace := (fun u : CrossSpace => iShellUncenterPoint (u,z)) ⁻¹' interior iBlock
  have hopen : IsOpen S := isOpen_interior.preimage hf
  have hsub : S⊆iCenteredParentSection z := by
    intro u hu
    exact (iShellUncenterPoint_mem_iBlock_iff z u).mp (interior_subset hu)
  refine ⟨subset_closure hq,?_⟩
  intro hi
  exact hp.2 ((interior_maximal hsub hopen) hi)

 theorem iShellOuterPhysicalPoint_frontier (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    joinCrossHeight ((3 : ℝ) • unitSquareDirection θ) (z : ℝ)∈frontier iBlock := by
  have h := iShellUncenterPoint_parent_frontier z (iShellParentRayPoint z θ) (iShellParentRayPoint_frontier z θ)
  unfold iShellUncenterPoint iShellParentRayPoint at h
  simpa only [sub_add_cancel] using h

 theorem iShellOriginalTargetHomeomorph_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellOriginalTargetHomeomorph ((⟨1,by norm_num⟩,θ),z) : UnitSpace)=
      joinCrossHeight ((3 : ℝ) • unitSquareDirection θ) (z : ℝ) := by
  rw [iShellOriginalTargetHomeomorph_apply,iShellMarkedPhysicalPoint_outer]
  have h := iShellAuxiliaryAmbient_fix_parent_frontier
    (joinCrossHeight ((3 : ℝ) • unitSquareDirection θ) (z : ℝ)) (iShellOuterPhysicalPoint_frontier z θ)
  have he := congrArg iShellAuxiliaryAmbient.symm h
  rw [Homeomorph.symm_apply_apply] at he
  exact he.symm

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_parent_frontier
#print axioms RicciVerification.Grushin.Wu.iShellOuterPhysicalPoint_frontier
#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph_outer
