module

public import RicciVerification.GrushinRoundSolidChildRegions

/-! ACTUAL refinement is continuous whenever its input is continuous
and explicitly coherent. Each child restriction uses its proved affine
inverse and every-closed-child equation. The finite closed cover pastes
these actual restrictions; no selector continuity is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem continuous_roundPrototypeShell (k : Bool) : Continuous (roundPrototypeShell k) := by
  cases k
  · exact continuous_subtype_val.comp iFiniteRoundShellHomeomorph.continuous_toFun
  · exact continuous_subtype_val.comp lFiniteRoundShellHomeomorph.continuous_toFun

 def roundSolidLeafAnnulusMap (w : roundSolidLeafRegion) : roundAnnulusCylinder :=
    roundSolidAsAnnulus w.val w.property

 theorem continuous_roundSolidLeafAnnulusMap : Continuous roundSolidLeafAnnulusMap := by
  have hc : Continuous (fun w : roundSolidLeafRegion => (w.val : UnitSpace)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact hc.subtype_mk _

 theorem continuousOn_roundSolidRefine_leaf (F : RoundSolidFamily) (k : Bool) :
    ContinuousOn (roundSolidRefine F k) roundSolidLeafRegion := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : roundSolidLeafRegion.domRestrict (roundSolidRefine F k)=
      fun w => roundPrototypeShell k (roundSolidLeafAnnulusMap w) := by
    funext w
    exact roundSolidRefine_leaf F k w.val w.property
  rw [he]
  exact (continuous_roundPrototypeShell k).comp continuous_roundSolidLeafAnnulusMap

 theorem continuousOn_roundSolidRefine_child {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (hc : ∀k : Bool,Continuous (F k)) (k : Bool) (j : Fin 49) :
    ContinuousOn (roundSolidRefine F k) (roundSolidChildRegion j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h0 : Continuous (fun q : roundSolidCylinder => roundSolidRefine F k (roundSolidSourceChild j q)) := by
    have he : (fun q : roundSolidCylinder => roundSolidRefine F k (roundSolidSourceChild j q))=
        roundSolidFamilyChild F k j := by
      funext q
      exact roundSolidRefine_sourceChild h k j q
    rw [he]
    exact continuous_roundSolidFamilyChild F hc k j
  have h1 := h0.comp (roundSolidChildRegionHomeomorph j).symm.continuous_toFun
  change Continuous (fun w : roundSolidChildRegion j =>
    roundSolidRefine F k (roundSolidSourceChild j ((roundSolidChildRegionHomeomorph j).symm w))) at h1
  have he : (fun w : roundSolidChildRegion j =>
      roundSolidRefine F k (roundSolidSourceChild j ((roundSolidChildRegionHomeomorph j).symm w)))=
      (roundSolidChildRegion j).domRestrict (roundSolidRefine F k) := by
    funext w
    rw [roundSolidChildRegionHomeomorph_symm_apply,roundSolidChildRegionInverse_right] <;> rfl
  rw [he] at h1
  exact h1

 theorem continuous_roundSolidRefine {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (hc : ∀k : Bool,Continuous (F k)) (k : Bool) :
    Continuous (roundSolidRefine F k) := by
  apply (locallyFinite_of_finite roundSolidCoverRegion).continuous
    roundSolidCoverRegion_cover roundSolidCoverRegion_closed
  intro i
  cases i with
  | none => exact continuousOn_roundSolidRefine_leaf F k
  | some j => exact continuousOn_roundSolidRefine_child h hc k j

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.continuous_roundPrototypeShell
#print axioms RicciVerification.Grushin.Wu.roundSolidLeafAnnulusMap
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidLeafAnnulusMap
#print axioms RicciVerification.Grushin.Wu.continuousOn_roundSolidRefine_leaf
#print axioms RicciVerification.Grushin.Wu.continuousOn_roundSolidRefine_child
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidRefine
