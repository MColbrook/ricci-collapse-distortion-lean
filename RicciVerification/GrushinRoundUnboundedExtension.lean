module

public import RicciVerification.GrushinRoundCentralValues

/-! ACTUAL continuous extension to ALL Euclidean three-space by the
proved two-sided central exhaustion. The bounded solid map is only called
with proved admissible inputs. Every valid index gives the same value,
so continuity follows by the OPEN exhaustion, not by selector continuity.
The original target translation/twist are retained. This is not yet a
Grushin metric embedding, injectivity or surjectivity theorem. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundCentralIndex (q : UnitSpace) : ℕ := Classical.choose (roundCentralSource_exists_iterate_open q)

 theorem roundCentralIndex_mem_open (q : UnitSpace) : q∈roundCentralOpenDomain (roundCentralIndex q) :=
    Classical.choose_spec (roundCentralSource_exists_iterate_open q)

 theorem roundCentralIndex_mem_closed (q : UnitSpace) : q∈roundCentralClosedDomain (roundCentralIndex q) :=
    roundCentralOpenDomain_subset_closed _ (roundCentralIndex_mem_open q)

 def roundUnboundedMap (q : UnitSpace) : UnitSpace :=
    roundCentralValue (roundCentralIndex q) ⟨q,roundCentralIndex_mem_closed q⟩

 theorem roundUnboundedMap_eq_value (n : ℕ) (q : UnitSpace) (hq : q∈roundCentralClosedDomain n) :
    roundUnboundedMap q=roundCentralValue n ⟨q,hq⟩ := by
  unfold roundUnboundedMap
  exact roundCentralValue_compatible (roundCentralIndex q) n q (roundCentralIndex_mem_closed q) hq

 theorem roundUnboundedMap_agrees_solid (q : roundSolidCylinder) :
    roundUnboundedMap (q : UnitSpace)=roundSolidLimit false q := by
  calc
    _ = roundCentralValue 0 ⟨(q : UnitSpace),q.property⟩ := roundUnboundedMap_eq_value 0 _ q.property
    _ = _ := rfl

 theorem continuousOn_roundUnboundedMap_closedDomain (n : ℕ) :
    ContinuousOn roundUnboundedMap (roundCentralClosedDomain n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (roundCentralClosedDomain n).domRestrict roundUnboundedMap=roundCentralValue n := by
    funext q
    exact roundUnboundedMap_eq_value n (q : UnitSpace) q.property
  rw [he]
  exact continuous_roundCentralValue n

 theorem continuousOn_roundUnboundedMap_openDomain (n : ℕ) :
    ContinuousOn roundUnboundedMap (roundCentralOpenDomain n) :=
    (continuousOn_roundUnboundedMap_closedDomain n).mono (roundCentralOpenDomain_subset_closed n)

 theorem continuous_roundUnboundedMap : Continuous roundUnboundedMap :=
    continuous_of_continuousOn_iUnion_of_isOpen continuousOn_roundUnboundedMap_openDomain
      roundCentralOpenDomain_isOpen roundCentralOpenDomain_cover

 theorem roundCentralTarget_forward_inverse_iterate_succ (n : ℕ) (v : UnitSpace) :
    roundCentralTarget (((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n+1]) v)=
      ((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n]) v := by
  rw [Function.iterate_succ_apply',roundCentralTarget.apply_symm_apply]

 theorem roundUnboundedMap_central (q : UnitSpace) :
    roundUnboundedMap (roundCentralSource q)=roundCentralTarget (roundUnboundedMap q) := by
  let n := roundCentralIndex q
  have hq : q∈roundCentralClosedDomain n := roundCentralIndex_mem_closed q
  have hnext : q∈roundCentralClosedDomain (n+1) := roundCentralClosedDomain_subset_succ n hq
  have hs : roundCentralSource q∈roundCentralClosedDomain n := by
    change (roundCentralSource^[n]) (roundCentralSource q)∈roundSolidCylinder
    rw [← Function.iterate_succ_apply]
    exact hnext
  have he : (⟨(roundCentralSource^[n]) (roundCentralSource q),hs⟩ : roundSolidCylinder)=
      ⟨(roundCentralSource^[n+1]) q,hnext⟩ := by
    apply Subtype.ext
    change (roundCentralSource^[n]) (roundCentralSource q)=(roundCentralSource^[n+1]) q
    rw [Function.iterate_succ_apply]
  have hf := congrArg (roundSolidLimit false) he
  rw [roundUnboundedMap_eq_value n (roundCentralSource q) hs,roundUnboundedMap_eq_value (n+1) q hnext]
  unfold roundCentralValue
  rw [hf,roundCentralTarget_forward_inverse_iterate_succ]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCentralIndex
#print axioms RicciVerification.Grushin.Wu.roundCentralIndex_mem_open
#print axioms RicciVerification.Grushin.Wu.roundCentralIndex_mem_closed
#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap
#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap_eq_value
#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap_agrees_solid
#print axioms RicciVerification.Grushin.Wu.continuousOn_roundUnboundedMap_closedDomain
#print axioms RicciVerification.Grushin.Wu.continuousOn_roundUnboundedMap_openDomain
#print axioms RicciVerification.Grushin.Wu.continuous_roundUnboundedMap
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_forward_inverse_iterate_succ
#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap_central
