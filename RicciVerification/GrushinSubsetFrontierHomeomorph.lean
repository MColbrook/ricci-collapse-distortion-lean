module

public import RicciVerification.GrushinAmbientExtension
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Restrict a genuine homeomorphism of closed subsets of the SAME
finite-dimensional normed real space to their actual ambient frontiers.
The earlier canonical invariance-of-domain supplier pays both directions.
No assumed extension of the subset map is used. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S T : Set E}

 def closedSubsetFrontierHomeomorph (hs : IsClosed S) (ht : IsClosed T) (H : S≃ₜT) :
    frontier S≃ₜfrontier T where
  toFun x := ⟨(H ⟨(x : E),hs.closure_subset x.property.1⟩ : E),
    subsetHomeomorph_preimage_frontier H.symm ⟨(x : E),hs.closure_subset x.property.1⟩ x.property⟩
  invFun y := ⟨(H.symm ⟨(y : E),ht.closure_subset y.property.1⟩ : E),
    subsetHomeomorph_preimage_frontier H ⟨(y : E),ht.closure_subset y.property.1⟩ y.property⟩
  left_inv x := by
    apply Subtype.ext
    change (H.symm (H ⟨(x : E),hs.closure_subset x.property.1⟩) : E)=(x : E)
    rw [Homeomorph.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    change (H (H.symm ⟨(y : E),ht.closure_subset y.property.1⟩) : E)=(y : E)
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := ((H.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtypeVal).subtype_mk _
  continuous_invFun := ((H.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtypeVal).subtype_mk _

 theorem closedSubsetFrontierHomeomorph_apply (hs : IsClosed S) (ht : IsClosed T) (H : S≃ₜT)
    (x : frontier S) :
    (closedSubsetFrontierHomeomorph hs ht H x : E)=(H ⟨(x : E),hs.closure_subset x.property.1⟩ : E) := rfl

 theorem closedSubsetFrontierHomeomorph_symm_apply (hs : IsClosed S) (ht : IsClosed T) (H : S≃ₜT)
    (y : frontier T) :
    ((closedSubsetFrontierHomeomorph hs ht H).symm y : E)=
      (H.symm ⟨(y : E),ht.closure_subset y.property.1⟩ : E) := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.closedSubsetFrontierHomeomorph
#print axioms RicciVerification.Grushin.Wu.closedSubsetFrontierHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.closedSubsetFrontierHomeomorph_symm_apply
