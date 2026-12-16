module

public import RicciVerification.GrushinLTransferCentralData
public import RicciVerification.GrushinLTransferParentMarking

/-! Whole-set inclusion of every ORIGINAL child in its enlarged collar,
and the actual marked I-to-L transfer on all first24 complete source strips.
Integer box certificates are lifted to real membership; equality of original
node/axis data is lifted to equality of actual child and strip maps. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iChildBlock_subset_iCollarChild (j : Fin 49) : iChildBlock j⊆iCollarChild j := by
  have h (a : Fin 2) : scaledIntegerBox 14 (iChildBox j a)⊆scaledIntegerBox 56 (iCollarBox j a) := by
    intro q hq r
    have hc := source_i_child_collar_containment j a r
    have hl : ((iCollarBox j a).lower r : ℝ)≤4*((iChildBox j a).lower r : ℝ) := by exact_mod_cast hc.1
    have hu : 4*((iChildBox j a).upper r : ℝ)≤((iCollarBox j a).upper r : ℝ) := by exact_mod_cast hc.2
    constructor <;> linarith only [hl,hu,(hq r).1,(hq r).2]
  rw [iChildBlock_eq_boxes,iCollarChild_eq_boxes]
  exact Set.union_subset_union (h 0) (h 1)

 theorem lChildMap_initial_eq (j : Fin 49) (hj : j.val<24) (q : UnitSpace) : lChildMap j q=iChildMap j q := by
  have hd := source_i_l_initial_child_data j hj
  ext r
  rw [lChildMap_coordinate,iChildMap_coordinate]
  simp only [Fin.sum_univ_three,(hd.2.2 0).1,(hd.2.2 0).2,(hd.2.2 1).2,(hd.2.2 2).2]

 theorem lStripMap_initial_eq (j : Fin 49) (hj : j.val<24) (q : UnitSpace) : lStripMap j q=iStripMap j q := by
  have hd := source_i_l_initial_child_data j hj
  unfold lStripMap iStripMap
  rw [hd.1]
  simp only [hd.2.1,lChildMap_initial_eq j hj]

 theorem iStripMap_mem_child (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) : iStripMap j q∈iChildBlock j := by
  have h := (iStripPieceHomeomorph j ⟨q,hq⟩).property
  rwa [iStripPieceHomeomorph_apply] at h

 def iStripParentPoint (j : Fin 49) (q : parameterStrip j) : iBlock :=
    ⟨iStripMap j q,iChildBlock_subset_parent j (iStripMap_mem_child j q.property)⟩

 theorem iStripParentPoint_apply (j : Fin 49) (q : parameterStrip j) :
    (iStripParentPoint j q : UnitSpace)=iStripMap j q := rfl

 theorem lMarkedParentHomeomorph_initial_piece (j : Fin 49) (hj : j.val<24) (q : parameterStrip j) :
    (lMarkedParentHomeomorph (iStripParentPoint j q) : UnitSpace)=lStripMap j (q : UnitSpace) := by
  have hc : (iStripParentPoint j q : UnitSpace)∈iCollarChild j :=
    iChildBlock_subset_iCollarChild j (iStripMap_mem_child j q.property)
  exact (lMarkedParentHomeomorph_initial_collar (iStripParentPoint j q) j hj hc).trans
    (lStripMap_initial_eq j hj (q : UnitSpace)).symm

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iChildBlock_subset_iCollarChild
#print axioms RicciVerification.Grushin.Wu.lChildMap_initial_eq
#print axioms RicciVerification.Grushin.Wu.lStripMap_initial_eq
#print axioms RicciVerification.Grushin.Wu.iStripMap_mem_child
#print axioms RicciVerification.Grushin.Wu.iStripParentPoint
#print axioms RicciVerification.Grushin.Wu.iStripParentPoint_apply
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_initial_piece
