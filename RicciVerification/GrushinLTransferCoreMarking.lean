module

public import RicciVerification.GrushinLTransferCentralStrips
public import RicciVerification.GrushinLTubeReflection
public import RicciVerification.GrushinParentFaces

/-! The ACTUAL parent homeomorphism transfers the ENTIRE ORIGINAL I tube
to the ORIGINAL L tube with EXACTLY the same transverse labels and original
source time. Initial strips, the full central lower half and the proved
whole-tube reflections pay every closed parameter point, including seams.
No unknown framed extension or boundary homotopy is supplied as a premise. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lMarkedParentHomeomorph

 def iOriginalCoreParentPoint (q : parameterCylinder) : iBlock :=
    ⟨(iClosedStripSystem.gluedHomeomorph q : UnitSpace),
      iThickCore_subset_parent (iClosedStripSystem.gluedHomeomorph q).property⟩

 theorem iOriginalCoreParentPoint_apply (q : parameterCylinder) :
    (iOriginalCoreParentPoint q : UnitSpace)=(iClosedStripSystem.gluedHomeomorph q : UnitSpace) := rfl

 theorem lMarkedParentHomeomorph_original_lower (q : parameterCylinder) (hq : (q : UnitSpace) 2≤49/2) :
    (lMarkedParentHomeomorph (iOriginalCoreParentPoint q) : UnitSpace)=
      (lClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property)
  let p : parameterStrip j := ⟨(q : UnitSpace),hj⟩
  have he : iOriginalCoreParentPoint q=iStripParentPoint j p := by
    apply Subtype.ext
    exact iClosedStripSystem_glued_apply j q hj
  rw [he,lClosedStripSystem_glued_apply j q hj]
  by_cases hj0 : j.val<24
  · exact lMarkedParentHomeomorph_initial_piece j hj0 p
  · have hj1 : j.val≤24 := by
      by_contra hn
      have hn' : 25≤j.val := by omega
      have hR : (25 : ℝ)≤(j.val : ℝ) := by exact_mod_cast hn'
      linarith only [hR,hj.2.2.1,hq]
    have hj2 : j.val=24 := by omega
    have hj3 : j=(24 : Fin 49) := Fin.ext hj2
    subst j
    exact lMarkedParentHomeomorph_central_piece_lower p hq

 theorem lMarkedParentHomeomorph_original_core (q : parameterCylinder) :
    (lMarkedParentHomeomorph (iOriginalCoreParentPoint q) : UnitSpace)=
      (lClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  by_cases hq : (q : UnitSpace) 2≤49/2
  · exact lMarkedParentHomeomorph_original_lower q hq
  · let q' : parameterCylinder :=
      ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩
    have hq' : (q' : UnitSpace) 2≤49/2 := by
      change (49 : ℝ)-(q : UnitSpace) 2≤49/2
      have h := lt_of_not_ge hq
      linarith only [h]
    have h := lMarkedParentHomeomorph_original_lower q' hq'
    rw [lMarkedParentHomeomorph_apply,iOriginalCoreParentPoint_apply] at h
    have hi : (iClosedStripSystem.gluedHomeomorph q' : UnitSpace)=
        iBlockReflection (iClosedStripSystem.gluedHomeomorph q : UnitSpace) :=
      iClosedStripSystem_glued_reflection q
    have hl : (lClosedStripSystem.gluedHomeomorph q' : UnitSpace)=
        lBlockReflection (lClosedStripSystem.gluedHomeomorph q : UnitSpace) :=
      lClosedStripSystem_glued_reflection q
    rw [hi,lMarkedParentPoint_reflection,hl] at h
    have he := congrArg lBlockReflection h
    rw [lBlockReflection_involution,lBlockReflection_involution] at he
    rw [lMarkedParentHomeomorph_apply,iOriginalCoreParentPoint_apply]
    exact he

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalCoreParentPoint
#print axioms RicciVerification.Grushin.Wu.iOriginalCoreParentPoint_apply
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_original_lower
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_original_core
