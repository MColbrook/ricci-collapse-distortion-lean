module

public import RicciVerification.GrushinLTransferCoreMarking

/-! Literal original tube membership and the actual image of the whole
parent complement, with its closure. Surjectivity and injectivity are paid
by the genuine parent and original closed-strip homeomorphisms. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lMarkedParentHomeomorph

 theorem lMarkedParentHomeomorph_core_iff (q : iBlock) :
    (q : UnitSpace)∈iThickCore ↔ (lMarkedParentHomeomorph q : UnitSpace)∈lThickCore := by
  constructor
  · intro hq
    let p : parameterCylinder := iClosedStripSystem.gluedHomeomorph.symm ⟨(q : UnitSpace),hq⟩
    have hp : iOriginalCoreParentPoint p=q := by
      apply Subtype.ext
      have h := congrArg (fun z : iThickCore => (z : UnitSpace))
        (iClosedStripSystem.gluedHomeomorph.apply_symm_apply ⟨(q : UnitSpace),hq⟩)
      exact h
    rw [←hp,lMarkedParentHomeomorph_original_core]
    exact (lClosedStripSystem.gluedHomeomorph p).property
  · intro hq
    let p : parameterCylinder := lClosedStripSystem.gluedHomeomorph.symm ⟨(lMarkedParentHomeomorph q : UnitSpace),hq⟩
    have he : lMarkedParentHomeomorph (iOriginalCoreParentPoint p)=lMarkedParentHomeomorph q := by
      apply Subtype.ext
      rw [lMarkedParentHomeomorph_original_core]
      exact congrArg Subtype.val (lClosedStripSystem.gluedHomeomorph.apply_symm_apply
        ⟨(lMarkedParentHomeomorph q : UnitSpace),hq⟩)
    have hp := lMarkedParentHomeomorph.injective he
    rw [←hp,iOriginalCoreParentPoint_apply]
    exact (iClosedStripSystem.gluedHomeomorph p).property

 theorem lMarkedParentHomeomorph_complement_image :
    lMarkedParentHomeomorph '' ((Subtype.val : iBlock → UnitSpace) ⁻¹' (iBlock\iThickCore))=
      ((Subtype.val : lBlock → UnitSpace) ⁻¹' (lBlock\lThickCore)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(lMarkedParentHomeomorph x).property,
      fun h => hx.2 ((lMarkedParentHomeomorph_core_iff x).mpr h)⟩
  · intro hy
    refine ⟨lMarkedParentHomeomorph.symm y,⟨(lMarkedParentHomeomorph.symm y).property,?_⟩,
      lMarkedParentHomeomorph.apply_symm_apply y⟩
    intro hx
    have hl := (lMarkedParentHomeomorph_core_iff (lMarkedParentHomeomorph.symm y)).mp hx
    rw [Homeomorph.apply_symm_apply] at hl
    exact hy.2 hl

 theorem lMarkedParentHomeomorph_complement_closure_image :
    lMarkedParentHomeomorph '' closure ((Subtype.val : iBlock → UnitSpace) ⁻¹' (iBlock\iThickCore))=
      closure ((Subtype.val : lBlock → UnitSpace) ⁻¹' (lBlock\lThickCore)) := by
  rw [Homeomorph.image_closure,lMarkedParentHomeomorph_complement_image]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_core_iff
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_complement_image
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_complement_closure_image
