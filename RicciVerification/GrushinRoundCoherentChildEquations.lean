module

public import RicciVerification.GrushinRoundCoherentChildCaps

/-! EVERY closed source-child equation for refinement of an arbitrary
explicit coherent family. Full filled-cap consistency pays all incident
height cells, and original whole outer charts pay the inclusive leaf
threshold. No fixedness or continuity of the input family is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidRefine_sourceChild_inner {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖<1) :
    roundSolidRefine F k (roundSolidSourceChild j q)=roundSolidFamilyChild F k j q := by
  let w := roundSolidSourceChild j q
  have hw : ‖crossCoordinates (w : UnitSpace)‖<(1/49 : ℝ) := by
    rw [roundSolidSourceChild_cross_norm]
    linarith only [hq]
  have hf := roundSolidRefine_inner F k w hw
  change roundSolidRefine F k w=roundSolidFamilyChild F k (roundHeightCell (roundSolidLevel w)) (roundSolidChildPreimage w hw.le) at hf
  exact hf.trans (roundSolidFamilyChild_consistent h k _ j _ q (roundSolidSourceChild_preimage w hw.le))

 theorem roundSolidRefine_sourceChild_outer {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidRefine F k (roundSolidSourceChild j q)=roundSolidFamilyChild F k j q := by
  have hr : (1/49 : ℝ)≤‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖ := by
    rw [roundSolidSourceChild_outer_radius j q hq]
  rw [roundSolidRefine_leaf F k _ hr,roundSolidSourceChild_outer_parameter j q hq,
    roundPrototypeShell_child_outer,roundSolidFamilyChild_outer h k j q hq]
  have he : (roundOuterCylinderParameter (roundSolidLevel q)
      ⟨crossCoordinates (q : UnitSpace),mem_sphere_zero_iff_norm.mpr hq⟩ : UnitSpace)=(q : UnitSpace) :=
    joinCrossHeight_crossCoordinates (q : UnitSpace)
  rw [he]

 theorem roundSolidRefine_sourceChild {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidRefine F k (roundSolidSourceChild j q)=roundSolidFamilyChild F k j q := by
  rcases lt_or_eq_of_le q.property.1 with hq | hq
  · exact roundSolidRefine_sourceChild_inner h k j q hq
  · exact roundSolidRefine_sourceChild_outer h k j q hq

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_sourceChild_inner
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_sourceChild_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_sourceChild
