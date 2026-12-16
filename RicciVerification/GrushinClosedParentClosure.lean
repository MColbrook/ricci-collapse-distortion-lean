module

public import RicciVerification.GrushinAnnulusCylinder
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry

/-! Relate a closure INSIDE a closed parent to the LITERAL ambient closure
of an actual subset of that parent. Both maps retain the actual ambient
point and are isometries. Canonical Mathlib closure_subtype is reused; no
ambient extension of a parent homeomorphism is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem closedParent_subtype_image_preimage {S A : Set UnitSpace} (hAS : A⊆S) :
    (Subtype.val : S → UnitSpace) '' ((Subtype.val : S → UnitSpace) ⁻¹' A)=A := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hq
    exact ⟨⟨q,hAS hq⟩,hq,rfl⟩

 def closedParentClosureHomeomorph {S A : Set UnitSpace} (hS : IsClosed S) (hAS : A⊆S) :
    closure ((Subtype.val : S → UnitSpace) ⁻¹' A)≃ₜclosure A where
  toFun p := ⟨(p.val : UnitSpace),by
    have h := closure_subtype.mp p.property
    rwa [closedParent_subtype_image_preimage hAS] at h⟩
  invFun q := ⟨⟨(q : UnitSpace),hS.closure_subset (closure_mono hAS q.property)⟩,by
    apply closure_subtype.mpr
    rw [closedParent_subtype_image_preimage hAS]
    exact q.property⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by intro q;apply Subtype.ext;rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

 theorem closedParentClosureHomeomorph_apply {S A : Set UnitSpace} (hS : IsClosed S) (hAS : A⊆S)
    (p : closure ((Subtype.val : S → UnitSpace) ⁻¹' A)) :
    (closedParentClosureHomeomorph hS hAS p : UnitSpace)=(p.val : UnitSpace) := rfl

 theorem closedParentClosureHomeomorph_symm_apply {S A : Set UnitSpace} (hS : IsClosed S) (hAS : A⊆S)
    (q : closure A) :
    ((closedParentClosureHomeomorph hS hAS).symm q).val.val=(q : UnitSpace) := rfl

 theorem closedParentClosureHomeomorph_isometry {S A : Set UnitSpace} (hS : IsClosed S) (hAS : A⊆S) :
    Isometry (closedParentClosureHomeomorph hS hAS) := by
  apply Isometry.of_dist_eq
  intro p q
  change dist (closedParentClosureHomeomorph hS hAS p : UnitSpace) (closedParentClosureHomeomorph hS hAS q : UnitSpace)=
    dist (p.val : UnitSpace) (q.val : UnitSpace)
  rw [closedParentClosureHomeomorph_apply,closedParentClosureHomeomorph_apply]

 theorem closedParentClosureHomeomorph_symm_isometry {S A : Set UnitSpace} (hS : IsClosed S) (hAS : A⊆S) :
    Isometry (closedParentClosureHomeomorph hS hAS).symm := by
  apply Isometry.of_dist_eq
  intro p q
  change dist ((closedParentClosureHomeomorph hS hAS).symm p).val.val
    ((closedParentClosureHomeomorph hS hAS).symm q).val.val=dist (p : UnitSpace) (q : UnitSpace)
  rw [closedParentClosureHomeomorph_symm_apply,closedParentClosureHomeomorph_symm_apply]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.closedParent_subtype_image_preimage
#print axioms RicciVerification.Grushin.Wu.closedParentClosureHomeomorph
#print axioms RicciVerification.Grushin.Wu.closedParentClosureHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.closedParentClosureHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.closedParentClosureHomeomorph_isometry
#print axioms RicciVerification.Grushin.Wu.closedParentClosureHomeomorph_symm_isometry
