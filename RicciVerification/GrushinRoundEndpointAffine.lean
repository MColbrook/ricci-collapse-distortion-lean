module

public import RicciVerification.GrushinRoundSolidFiniteDepth
public import RicciVerification.GrushinOriginalStraightStubs

/-! Exact ORIGINAL endpoint-child affine formulas on ALL real reference
points. Ordinary kernel-decide certificates retain the original endpoint
frames and twists. They are lifted to universal true Euclidean point
identities, needed for limiting cap profiles; no cap coherence is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem source_i_endpoint_affine_data : ∀j : Fin 49,(j=0 ∨ j=48) →
    UnitStraight iCoreVertices j ∧ iChildTwist j=0 ∧
      unitPoint iCoreVertices j 0=(if j=0 then (0,0,0) else (0,0,12)) ∧
      ∀k : Fin 3,unitAxis iCoreVertices j k=(![(1,0,0),(0,1,0),(0,0,1)] : Fin 3 → GridPoint) k := by decide

 theorem source_l_last_endpoint_affine_data :
    UnitStraight lCoreVertices 48 ∧ lChildTwist 48=2 ∧ unitPoint lCoreVertices 48 0=(0,5,7) ∧
      ∀k : Fin 3,unitAxis lCoreVertices 48 k=(![(-1,0,0),(0,0,1),(0,1,0)] : Fin 3 → GridPoint) k := by decide

 theorem iEndpointChildMap_apply (j : Fin 49) (hj : j=0 ∨ j=48) (q : UnitSpace) :
    iChildMap j (quarterInput (iChildTwist j) q)=
      stripPoint (q 0/7) (q 1/7) (if j=0 then q 2/7 else 6+q 2/7) := by
  have h := source_i_endpoint_affine_data j hj
  ext k
  rw [iChildMap_coordinate,h.2.2.1,Fin.sum_univ_three,h.2.2.2 0,h.2.2.2 1,h.2.2.2 2,h.2.1]
  by_cases hz : j=0 <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,quarterInput,quarterX,quarterY,corePoint,gridCoord,stripPoint,hz] <;> ring

 theorem lLastEndpointChildMap_apply (q : UnitSpace) :
    lChildMap 48 (quarterInput (lChildTwist 48) q)=
      stripPoint (q 0/7) (5/2+q 2/7) (7/2-q 1/7) := by
  have h := source_l_last_endpoint_affine_data
  ext k
  rw [lChildMap_coordinate,h.2.2.1,Fin.sum_univ_three,h.2.2.2 0,h.2.2.2 1,h.2.2.2 2,h.2.1]
  fin_cases k <;>
    norm_num [Fin.sum_univ_three,quarterInput,quarterX,quarterY,corePoint,gridCoord,stripPoint] <;> ring

 theorem roundPrototypeChild_first_apply (k : Bool) (q : UnitSpace) :
    roundPrototypeChild k 0 (quarterInput (roundPrototypeTwist k 0) q)=
      stripPoint (q 0/7) (q 1/7) (q 2/7) := by
  have hI : iChildMap 0 (quarterInput (iChildTwist 0) q)=stripPoint (q 0/7) (q 1/7) (q 2/7) := by
    simpa using iEndpointChildMap_apply 0 (Or.inl rfl) q
  cases k
  · exact hI
  · change lChildMap 0 (quarterInput (lChildTwist 0) q)=_
    rw [lChildMap_initial_eq 0 (by decide),(source_i_l_initial_child_data 0 (by decide)).1]
    exact hI

 theorem roundPrototypeChild_last_apply (k : Bool) (q : UnitSpace) :
    roundPrototypeChild k 48 (quarterInput (roundPrototypeTwist k 48) q)=
      if k then stripPoint (q 0/7) (5/2+q 2/7) (7/2-q 1/7)
      else stripPoint (q 0/7) (q 1/7) (6+q 2/7) := by
  cases k
  · simp only [roundPrototypeChild,roundPrototypeTwist,Bool.false_eq_true,ite_false]
    simpa only [Fin.reduceEq,ite_false] using iEndpointChildMap_apply 48 (Or.inr rfl) q
  · exact lLastEndpointChildMap_apply q

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_endpoint_affine_data
#print axioms RicciVerification.Grushin.Wu.source_l_last_endpoint_affine_data
#print axioms RicciVerification.Grushin.Wu.iEndpointChildMap_apply
#print axioms RicciVerification.Grushin.Wu.lLastEndpointChildMap_apply
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChild_first_apply
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChild_last_apply
