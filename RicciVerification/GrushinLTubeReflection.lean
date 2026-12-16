module

public import RicciVerification.GrushinLStripReflection
public import RicciVerification.GrushinTubeReflection

/-! Actual SAME-label reflection of the ENTIRE ORIGINAL glued L tube,
including every closed seam. Source time is49-t; the ACTUAL affine point
reflection is(x,7/2-z,7/2-y). The existing ROOT-authored whole-I gluing proof
is adapted using the separately proved universal real L strip identity.
Unlabelled set symmetry or integer node checks alone do not supply this result. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

theorem lClosedStripSystem_glued_reflection (q : parameterCylinder) :
    (lClosedStripSystem.gluedHomeomorph
      ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩ : UnitSpace)=
      lBlockReflection (lClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  let q' : parameterCylinder :=
    ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property)
  have hj' : (q' : UnitSpace)∈parameterStrip (reverseUnit j) :=
    parameterLongitudinalReflection_mem_strip j hj
  change (lClosedStripSystem.gluedHomeomorph q' : UnitSpace)=_
  rw [lClosedStripSystem_glued_apply (reverseUnit j) q' hj',lClosedStripSystem_glued_apply j q hj]
  have h := lStripMap_reflection j ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)
    hj.2.2.1 hj.2.2.2
  have he : stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)=(q : UnitSpace) :=
    (eq_stripPoint_of_third q _ rfl).symm
  rw [he] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lClosedStripSystem_glued_reflection
