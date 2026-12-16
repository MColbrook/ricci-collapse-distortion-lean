module

public import RicciVerification.GrushinRoundSolidContinuity
public import RicciVerification.GrushinCurveSeparation

/-! Full solid-map separation reuses the already proved actual CHILD-BOX
geometry. These geometric lemmas quantify over ALL child points; no
identity between the older axis curve and the new solid limit is assumed.
Actual output/source quarter order and literal prototype parents remain. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 def roundPrototypeCurveKind (k : Bool) : CurveKind := if k then 1 else 0

 def roundPrototypeChildBlock (k : Bool) (j : Fin 49) : Set UnitSpace := if k then lChildBlock j else iChildBlock j

 theorem roundPrototypeCurveKind_parent (k : Bool) :
    curveParent (roundPrototypeCurveKind k)=roundPrototypeParent k := by
  cases k <;> norm_num [roundPrototypeCurveKind,curveParent,roundPrototypeParent]

 theorem roundPrototypeCurveKind_childSet (k : Bool) (j : Fin 49) :
    curveChildSet (roundPrototypeCurveKind k) j=roundPrototypeChildBlock k j := by
  cases k <;> norm_num [roundPrototypeCurveKind,curveChildSet,roundPrototypeChildBlock]

 theorem roundPrototypeChildBlock_mem (k : Bool) (j : Fin 49) {v : UnitSpace}
    (hv : v∈(if roundPrototypeStraight k j then iBlock else lBlock : Set UnitSpace)) :
    roundPrototypeChild k j v∈roundPrototypeChildBlock k j := by
  cases k
  · change iChildMap j v∈iChildBlock j
    apply Set.mem_image_of_mem
    by_cases hs : UnitStraight iCoreVertices j <;> simpa [roundPrototypeStraight,hs] using hv
  · change lChildMap j v∈lChildBlock j
    apply Set.mem_image_of_mem
    by_cases hs : UnitStraight lCoreVertices j <;> simpa [roundPrototypeStraight,hs] using hv

 theorem roundSolidFamilyChild_mem_child (F : RoundSolidFamily) (hF : RoundSolidFamilyInParents F)
    (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidFamilyChild F k j q∈roundPrototypeChildBlock k j := by
  unfold roundSolidFamilyChild
  apply roundPrototypeChildBlock_mem
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    have hp := hF false q
    change F false q∈iBlock at hp
    exact (quarterInput_mem_iBlock_iff _ _).mp hp
  · simp only [hs,ite_false]
    exact hF true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)

 theorem roundSolidChildLimit_mem_child (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidChildLimit k j q∈roundPrototypeChildBlock k j := by
  rw [← roundSolidFamilyChild_actualLimit]
  exact roundSolidFamilyChild_mem_child roundSolidLimit (fun a p => roundSolidLimit_mem a p) k j q

 theorem roundSolidLimit_sourceChild_mem_child (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidSourceChild j q)∈roundPrototypeChildBlock k j := by
  rw [roundSolidLimit_sourceChild]
  exact roundSolidChildLimit_mem_child k j q

 theorem roundSolidLimit_nonadjacent_child_gap (k : Bool) (i j : Fin 49) (hij : i.val+1<j.val)
    (q p : roundSolidCylinder) :
    (1/14 : ℝ)≤dist (roundSolidLimit k (roundSolidSourceChild i q)) (roundSolidLimit k (roundSolidSourceChild j p)) := by
  apply curveChildSet_nonadjacent_gap (roundPrototypeCurveKind k) hij
  · rw [roundPrototypeCurveKind_childSet]
    exact roundSolidLimit_sourceChild_mem_child k i q
  · rw [roundPrototypeCurveKind_childSet]
    exact roundSolidLimit_sourceChild_mem_child k j p

 theorem roundSolidLimit_child_entry_clearance (k : Bool) (j : Fin 49) (hj : 0<j.val)
    (q : roundSolidCylinder) : (1/14 : ℝ)≤roundSolidLimit k (roundSolidSourceChild j q) 2 := by
  exact curveChild_entry_clearance (roundPrototypeCurveKind k) j hj (by
    rw [roundPrototypeCurveKind_childSet]
    exact roundSolidLimit_sourceChild_mem_child k j q)

 theorem roundSolidLimit_child_exit_clearance (k : Bool) (j : Fin 49) (hj : j.val<48)
    (q : roundSolidCylinder) :
    (1/14 : ℝ)≤curveExit (roundPrototypeCurveKind k) (roundSolidLimit k (roundSolidSourceChild j q)) := by
  exact curveChild_exit_clearance (roundPrototypeCurveKind k) j hj (by
    rw [roundPrototypeCurveKind_childSet]
    exact roundSolidLimit_sourceChild_mem_child k j q)

 theorem roundSolidLimit_face_normals_nonneg (k : Bool) (q : roundSolidCylinder) :
    0≤roundSolidLimit k q 2 ∧ 0≤curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q) := by
  have hp : roundSolidLimit k q∈curveParent (roundPrototypeCurveKind k) := by
    rw [roundPrototypeCurveKind_parent]
    exact roundSolidLimit_mem k q
  exact ⟨curveEntry_nonneg _ hp,curveExit_nonneg _ hp⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeCurveKind
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChildBlock
#print axioms RicciVerification.Grushin.Wu.roundPrototypeCurveKind_parent
#print axioms RicciVerification.Grushin.Wu.roundPrototypeCurveKind_childSet
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChildBlock_mem
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_mem_child
#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit_mem_child
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_sourceChild_mem_child
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_nonadjacent_child_gap
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_child_entry_clearance
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_child_exit_clearance
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_face_normals_nonneg
