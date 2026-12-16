module

public import RicciVerification.GrushinRoundShellStrictCore
public import RicciVerification.GrushinRoundParentPaths

/-! The literal closed core and its finite-shell interface. Every
interface point has an ACTUAL full-limit preimage of radius exactly1/49.
Controlled paths through either parent meet that interface, with distances
to both endpoints bounded by3180 times their genuine Euclidean distance. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem roundPrototypeThickCore_closed (k : Bool) : IsClosed (roundPrototypeThickCore k) := by
  cases k
  · change IsClosed (⋃j : Fin 49,iChildBlock j)
    apply isClosed_iUnion_of_finite
    intro j
    rw [iChildBlock_eq_boxes]
    exact (scaledIntegerBox_isClosed _ _).union (scaledIntegerBox_isClosed _ _)
  · change IsClosed (⋃j : Fin 49,lChildBlock j)
    apply isClosed_iUnion_of_finite
    intro j
    rw [lChildBlock_eq_boxes]
    exact (scaledIntegerBox_isClosed _ _).union (scaledIntegerBox_isClosed _ _)

 theorem roundSolidLimit_inner_mem_core (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤1/49) :
    roundSolidLimit k q∈roundPrototypeThickCore k := by
  let j := roundHeightCell (roundSolidLevel q)
  let p := roundSolidChildPreimage q hr
  have hc := roundSolidLimit_sourceChild_mem_child k j p
  have he := roundSolidSourceChild_preimage q hr
  change roundSolidSourceChild j p=q at he
  rw [he] at hc
  cases k
  · exact mem_iUnion_of_mem j hc
  · exact mem_iUnion_of_mem j hc

 theorem roundPrototypeShell_surjective (k : Bool) (v : UnitSpace)
    (hv : v∈closure (roundPrototypeParent k\roundPrototypeThickCore k)) :
    ∃q : roundAnnulusCylinder,roundPrototypeShell k q=v := by
  cases k
  · let q := iFiniteRoundShellHomeomorph.symm ⟨v,hv⟩
    exact ⟨q,congrArg (fun z : closure (iBlock\iThickCore) => (z : UnitSpace))
      (iFiniteRoundShellHomeomorph.apply_symm_apply ⟨v,hv⟩)⟩
  · let q := lFiniteRoundShellHomeomorph.symm ⟨v,hv⟩
    exact ⟨q,congrArg (fun z : closure (lBlock\lThickCore) => (z : UnitSpace))
      (lFiniteRoundShellHomeomorph.apply_symm_apply ⟨v,hv⟩)⟩

 theorem roundSolidLimit_core_interface_preimage (k : Bool) (v : UnitSpace)
    (hv : v∈roundPrototypeThickCore k∩closure (roundPrototypeParent k\roundPrototypeThickCore k)) :
    ∃w : roundSolidCylinder,‖crossCoordinates (w : UnitSpace)‖=(1/49 : ℝ) ∧ roundSolidLimit k w=v := by
  obtain ⟨q,hq⟩ := roundPrototypeShell_surjective k v hv.2
  have hr := roundPrototypeShell_core_preimage_radius k q (by rw [hq];exact hv.1)
  let w : roundSolidCylinder := ⟨(q : UnitSpace),roundAnnulusCylinder_subset_solid q.property⟩
  have hw : (1/49 : ℝ)≤‖crossCoordinates (w : UnitSpace)‖ := hr.ge
  refine ⟨w,hr,?_⟩
  rw [roundSolidLimit_leaf k w hw]
  have he : roundSolidAsAnnulus w hw=q := Subtype.ext rfl
  rw [he]
  exact hq

 theorem roundPrototypeParent_core_first_hit (k : Bool) (x y : UnitSpace)
    (hx : x∈roundPrototypeParent k) (hy : y∈roundPrototypeParent k)
    (hstart : x∈closure (roundPrototypeParent k\roundPrototypeThickCore k))
    (hend : y∈roundPrototypeThickCore k) :
    ∃v∈roundPrototypeThickCore k∩closure (roundPrototypeParent k\roundPrototypeThickCore k),
      dist v x≤3180*dist x y ∧ dist v y≤3180*dist x y := by
  have he := roundPrototypeParentPath_endpoints k x y hx hy
  obtain ⟨t,ht,hcore,hcl⟩ := continuous_path_closed_first_hit
    (roundPrototypeParent k) (roundPrototypeThickCore k) (roundPrototypeThickCore_closed k)
    (roundPrototypeParentPath k x y) (continuous_roundPrototypeParentPath k x y)
    (fun t ht => (roundPrototypeParentPath_mem_and_bounds k x y hx hy t ht).1)
    (by rw [he.1];exact hstart) (by rw [he.2];exact hend)
  have hd := (roundPrototypeParentPath_mem_and_bounds k x y hx hy t ht).2
  exact ⟨roundPrototypeParentPath k x y t,⟨hcore,hcl⟩,hd.1,hd.2⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeThickCore_closed
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_inner_mem_core
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_surjective
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_core_interface_preimage
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent_core_first_hit
