module

public import RicciVerification.GrushinRoundCentralSourceExhaustion
public import RicciVerification.GrushinLTransferCentralData

/-! ACTUAL central I-child conjugacy and its target inverse iterations.
The target is the ORIGINAL affine child similarity after its ACTUAL quarter
twist, retaining all translations. It is not replaced by scalar scaling.
Central straightness reuses the earlier ordinary kernel certificate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundCentralChild_straight : UnitStraight iCoreVertices 24 := source_central_child_kinds.1

 def roundCentralTarget : UnitSpace≃ₜUnitSpace :=
    (quarterHomeomorph (iChildTwist (24 : Fin 49))).trans (iSimilarityHomeomorph (24 : Fin 49))

 theorem roundCentralTarget_apply (v : UnitSpace) :
    roundCentralTarget v=iChildMap (24 : Fin 49) (quarterInput (iChildTwist (24 : Fin 49)) v) := rfl

 theorem roundCentralTarget_dist (v w : UnitSpace) :
    dist (roundCentralTarget v) (roundCentralTarget w)=dist v w/7 := by
  rw [roundCentralTarget_apply,roundCentralTarget_apply,iChildMap_dist,quarterInput_dist]

 theorem roundSolidLimit_central (q : roundSolidCylinder) :
    roundSolidLimit false (roundSolidSourceChild (24 : Fin 49) q)=roundCentralTarget (roundSolidLimit false q) := by
  rw [roundSolidLimit_sourceChild,roundCentralTarget_apply]
  simp only [roundSolidChildLimit,roundPrototypeChild,roundPrototypeStraight,roundPrototypeTwist,
    Bool.false_eq_true,ite_false,roundCentralChild_straight,ite_true]

 theorem roundSolidLimit_central_iterate (n : ℕ) (q : roundSolidCylinder) :
    roundSolidLimit false (((roundSolidSourceChild (24 : Fin 49))^[n]) q)=
      ((roundCentralTarget : UnitSpace→ UnitSpace)^[n]) (roundSolidLimit false q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply',roundSolidLimit_central,ih,Function.iterate_succ_apply']

 theorem roundCentralTarget_fixed_centerImage :
    roundCentralTarget (roundSolidLimit false ⟨roundCentralSourceCenter,
      roundSolidOpenCylinder_subset_solid roundCentralSourceCenter_mem_open⟩)=
      roundSolidLimit false ⟨roundCentralSourceCenter,
        roundSolidOpenCylinder_subset_solid roundCentralSourceCenter_mem_open⟩ := by
  let c : roundSolidCylinder := ⟨roundCentralSourceCenter,roundSolidOpenCylinder_subset_solid roundCentralSourceCenter_mem_open⟩
  change roundCentralTarget (roundSolidLimit false c)=roundSolidLimit false c
  have hs : roundSolidSourceChild (24 : Fin 49) c=c := by
    apply Subtype.ext
    exact roundCentralSource_fixed_center
  have he := roundSolidLimit_central c
  rw [hs] at he
  exact he.symm

 theorem roundCentralTarget_inverse_iterate_cancel (n : ℕ) (v : UnitSpace) :
    ((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n])
      (((roundCentralTarget : UnitSpace→ UnitSpace)^[n]) v)=v := by
  have h : Function.LeftInverse (roundCentralTarget.symm : UnitSpace→ UnitSpace) (roundCentralTarget : UnitSpace→ UnitSpace) :=
    roundCentralTarget.symm_apply_apply
  exact h.iterate n v

 theorem roundCentralTarget_iterate_inverse_cancel (n : ℕ) (v : UnitSpace) :
    ((roundCentralTarget : UnitSpace→ UnitSpace)^[n])
      (((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n]) v)=v := by
  have h : Function.LeftInverse (roundCentralTarget : UnitSpace→ UnitSpace) (roundCentralTarget.symm : UnitSpace→ UnitSpace) :=
    roundCentralTarget.apply_symm_apply
  exact h.iterate n v

 theorem roundCentralTarget_inverse_iterate_succ (n : ℕ) (v : UnitSpace) :
    ((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n+1]) (roundCentralTarget v)=
      ((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n]) v := by
  rw [Function.iterate_succ_apply,roundCentralTarget.symm_apply_apply]

 theorem continuous_roundCentralTarget_inverse_iterate (n : ℕ) :
    Continuous ((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n]) :=
    roundCentralTarget.symm.continuous_toFun.iterate n

 theorem continuous_roundCentralSource_iterate (n : ℕ) : Continuous (roundCentralSource^[n]) :=
    continuous_roundCentralSource.iterate n

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCentralChild_straight
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_apply
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_dist
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_central
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_central_iterate
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_fixed_centerImage
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_inverse_iterate_cancel
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_iterate_inverse_cancel
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_inverse_iterate_succ
#print axioms RicciVerification.Grushin.Wu.continuous_roundCentralTarget_inverse_iterate
#print axioms RicciVerification.Grushin.Wu.continuous_roundCentralSource_iterate
