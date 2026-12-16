module

public import RicciVerification.GrushinRoundSolidChildSeparation

/-! Actual adjacent full solid-child normal separation. The original
all-real-point signed-axis seam estimate is reused with the ACTUAL twisted
reference outputs. The old axis curve is never identified with this map.
Nonnegative reference clearances use explicit parent-valuedness. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundPrototypeCurveKind_childMap (k : Bool) (j : Fin 49) (v : UnitSpace) :
    curveChild (roundPrototypeCurveKind k) j v=roundPrototypeChild k j v := by
  cases k <;> norm_num [roundPrototypeCurveKind,curveChild,roundPrototypeChild]

 theorem roundPrototypeCurveKind_childKind (k : Bool) (j : Fin 49) :
    curveChildKind (roundPrototypeCurveKind k) j=(if roundPrototypeStraight k j then 0 else 1) := by
  cases k
  · by_cases hs : UnitStraight iCoreVertices j <;>
      simp [roundPrototypeCurveKind,curveChildKind,curveVertices,roundPrototypeStraight,hs]
  · by_cases hs : UnitStraight lCoreVertices j <;>
      simp [roundPrototypeCurveKind,curveChildKind,curveVertices,roundPrototypeStraight,hs]

 def roundSolidChildReference (F : RoundSolidFamily) (k : Bool) (j : Fin 49) (q : roundSolidCylinder) : UnitSpace :=
    if roundPrototypeStraight k j then quarterInput (roundPrototypeTwist k j) (F false q)
    else F true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)

 theorem roundSolidFamilyChild_as_curveChild (F : RoundSolidFamily) (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidFamilyChild F k j q=curveChild (roundPrototypeCurveKind k) j (roundSolidChildReference F k j q) := by
  rw [roundPrototypeCurveKind_childMap]
  rfl

 theorem roundSolidChildReference_mem_parent (F : RoundSolidFamily) (hF : RoundSolidFamilyInParents F)
    (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidChildReference F k j q∈curveParent (curveChildKind (roundPrototypeCurveKind k) j) := by
  rw [roundPrototypeCurveKind_childKind]
  unfold roundSolidChildReference
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    change quarterInput (roundPrototypeTwist k j) (F false q)∈iBlock
    exact (quarterInput_mem_iBlock_iff _ _).mp (hF false q)
  · simp only [hs,ite_false]
    change F true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)∈lBlock
    exact hF true _

 theorem roundSolidChildReference_entry_nonneg (F : RoundSolidFamily) (hF : RoundSolidFamilyInParents F)
    (k : Bool) (j : Fin 49) (q : roundSolidCylinder) : 0≤curveEntry (roundSolidChildReference F k j q) :=
    curveEntry_nonneg _ (roundSolidChildReference_mem_parent F hF k j q)

 theorem roundSolidChildReference_exit_nonneg (F : RoundSolidFamily) (hF : RoundSolidFamilyInParents F)
    (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    0≤curveExit (curveChildKind (roundPrototypeCurveKind k) j) (roundSolidChildReference F k j q) :=
    curveExit_nonneg _ (roundSolidChildReference_mem_parent F hF k j q)

 theorem roundSolidChildReference_entry (F : RoundSolidFamily) (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    curveEntry (roundSolidChildReference F k j q)=
      if roundPrototypeStraight k j then F false q 2
      else F true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q) 2 := by
  unfold roundSolidChildReference
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    exact quarterInput_height _ _
  · simp only [hs,ite_false]
    rfl

 theorem roundSolidChildReference_exit (F : RoundSolidFamily) (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    curveExit (curveChildKind (roundPrototypeCurveKind k) j) (roundSolidChildReference F k j q)=
      if roundPrototypeStraight k j then 7-F false q 2
      else 7/2-F true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q) 1 := by
  rw [roundPrototypeCurveKind_childKind]
  unfold roundSolidChildReference
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    change 7-quarterInput (roundPrototypeTwist k j) (F false q) 2=7-F false q 2
    rw [quarterInput_height]
  · simp only [hs,ite_false]
    rfl

 theorem roundSolidFamilyChild_adjacent_normal_gap (F : RoundSolidFamily) (k : Bool) (i : Fin 48)
    (q p : roundSolidCylinder) :
    (curveExit (curveChildKind (roundPrototypeCurveKind k) i.castSucc) (roundSolidChildReference F k i.castSucc q)+
      curveEntry (roundSolidChildReference F k i.succ p))/7≤
      dist (roundSolidFamilyChild F k i.castSucc q) (roundSolidFamilyChild F k i.succ p) := by
  rw [roundSolidFamilyChild_as_curveChild,roundSolidFamilyChild_as_curveChild]
  exact curveChild_normal_gap (roundPrototypeCurveKind k) i _ _

 theorem roundSolidLimit_adjacent_normal_gap (k : Bool) (i : Fin 48) (q p : roundSolidCylinder) :
    (curveExit (curveChildKind (roundPrototypeCurveKind k) i.castSucc) (roundSolidChildReference roundSolidLimit k i.castSucc q)+
      curveEntry (roundSolidChildReference roundSolidLimit k i.succ p))/7≤
      dist (roundSolidLimit k (roundSolidSourceChild i.castSucc q))
        (roundSolidLimit k (roundSolidSourceChild i.succ p)) := by
  rw [roundSolidLimit_sourceChild,roundSolidLimit_sourceChild,← roundSolidFamilyChild_actualLimit,
    ← roundSolidFamilyChild_actualLimit]
  exact roundSolidFamilyChild_adjacent_normal_gap roundSolidLimit k i q p

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeCurveKind_childMap
#print axioms RicciVerification.Grushin.Wu.roundPrototypeCurveKind_childKind
#print axioms RicciVerification.Grushin.Wu.roundSolidChildReference
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_as_curveChild
#print axioms RicciVerification.Grushin.Wu.roundSolidChildReference_mem_parent
#print axioms RicciVerification.Grushin.Wu.roundSolidChildReference_entry_nonneg
#print axioms RicciVerification.Grushin.Wu.roundSolidChildReference_exit_nonneg
#print axioms RicciVerification.Grushin.Wu.roundSolidChildReference_entry
#print axioms RicciVerification.Grushin.Wu.roundSolidChildReference_exit
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_adjacent_normal_gap
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_adjacent_normal_gap
