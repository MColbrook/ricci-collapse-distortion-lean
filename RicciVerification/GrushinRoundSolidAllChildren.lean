module

public import RicciVerification.GrushinRoundSolidChildConsistency

/-! The ACTUAL coupled limit satisfies EVERY original child equation on
the ENTIRE closed solid source child. The radius-one outer face is paid
by original finite shell boundary charts; strict interior uses exhaustive
closed-cell overlap consistency. All caps, seams and the axis are included.
This does not yet assert continuity, injectivity or global metric bounds. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable
attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem roundSolidLimit_I_outer (q : roundSolidCylinder) (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidLimit false q=markedStraightAnnulusMap (q : UnitSpace) := by
  have hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ := by rw [hq];norm_num
  rw [roundSolidLimit_leaf false q hr]
  change (iFiniteRoundShellHomeomorph (roundSolidAsAnnulus q hr) : UnitSpace)=_
  exact iFiniteRoundShellHomeomorph_outer _ hq

 theorem roundSolidLimit_L_outer (q : roundSolidCylinder) (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidLimit true q=lMarkedRoundAnnulusMap (q : UnitSpace) := by
  have hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ := by rw [hq];norm_num
  rw [roundSolidLimit_leaf true q hr]
  change (lFiniteRoundShellHomeomorph (roundSolidAsAnnulus q hr) : UnitSpace)=_
  exact lFiniteRoundShellHomeomorph_outer _ hq

 theorem roundSolidChildLimit_outer (k : Bool) (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidChildLimit k j q=roundPrototypeChild k j
      (if roundPrototypeStraight k j then quarterInput (roundPrototypeTwist k j) (markedStraightAnnulusMap (q : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (roundPrototypeTwist k j) (q : UnitSpace))) := by
  unfold roundSolidChildLimit
  by_cases hs : roundPrototypeStraight k j
  · rw [if_pos hs,if_pos hs,roundSolidLimit_I_outer q hq]
  · have hq' : ‖crossCoordinates (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q : UnitSpace)‖=1 := by
      rw [quarterRoundSolidHomeomorph_cross_norm,hq]
    rw [if_neg hs,if_neg hs,roundSolidLimit_L_outer _ hq',quarterRoundSolidHomeomorph_apply]

 theorem roundPrototypeShell_child_outer (k : Bool) (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    roundPrototypeShell k (roundSourceChildBoundaryParameter j s θ)=roundPrototypeChild k j
      (if roundPrototypeStraight k j then quarterInput (roundPrototypeTwist k j)
        (markedStraightAnnulusMap (roundOuterCylinderParameter s θ : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (roundPrototypeTwist k j) (roundOuterCylinderParameter s θ : UnitSpace))) := by
  cases k
  · by_cases hs : UnitStraight iCoreVertices j <;>
      simpa [roundPrototypeShell,roundPrototypeChild,roundPrototypeStraight,roundPrototypeTwist,hs] using
        iFiniteRoundShellHomeomorph_child_outer j s θ
  · by_cases hs : UnitStraight lCoreVertices j <;>
      simpa [roundPrototypeShell,roundPrototypeChild,roundPrototypeStraight,roundPrototypeTwist,hs] using
        lFiniteRoundShellHomeomorph_child_outer j s θ

 theorem roundSolidSourceChild_outer_radius (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    ‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖=(1/49 : ℝ) := by
  rw [roundSolidSourceChild_cross_norm,hq,mul_one]

 theorem roundSolidAsAnnulus_outer_parameter (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidAsAnnulus q (by rw [hq];norm_num)=roundOuterCylinderParameter (roundSolidLevel q)
      ⟨crossCoordinates (q : UnitSpace),mem_sphere_zero_iff_norm.mpr hq⟩ := by
  apply Subtype.ext
  exact (joinCrossHeight_crossCoordinates (q : UnitSpace)).symm

 theorem roundSolidSourceChild_outer_parameter (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidAsAnnulus (roundSolidSourceChild j q) (by rw [roundSolidSourceChild_outer_radius j q hq])=
      roundSourceChildBoundaryParameter j (roundSolidLevel q)
        ⟨crossCoordinates (q : UnitSpace),mem_sphere_zero_iff_norm.mpr hq⟩ := by
  apply Subtype.ext
  rw [roundSolidAsAnnulus_apply,roundSolidSourceChild_apply,roundSourceChildBoundaryParameter_apply,
    roundOuterCylinderParameter_apply]
  exact congrArg (roundSourceChildMap j) (joinCrossHeight_crossCoordinates (q : UnitSpace)).symm

 theorem roundSolidLimit_sourceChild_outer (k : Bool) (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidLimit k (roundSolidSourceChild j q)=roundSolidChildLimit k j q := by
  have hr : (1/49 : ℝ)≤‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖ := by
    rw [roundSolidSourceChild_outer_radius j q hq]
  rw [roundSolidLimit_leaf k _ hr,roundSolidSourceChild_outer_parameter j q hq,
    roundPrototypeShell_child_outer,roundSolidChildLimit_outer k j q hq]
  have he : (roundOuterCylinderParameter (roundSolidLevel q)
      ⟨crossCoordinates (q : UnitSpace),mem_sphere_zero_iff_norm.mpr hq⟩ : UnitSpace)=(q : UnitSpace) :=
    joinCrossHeight_crossCoordinates (q : UnitSpace)
  rw [he]

 theorem roundSolidLimit_sourceChild (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidSourceChild j q)=roundSolidChildLimit k j q := by
  rcases lt_or_eq_of_le q.property.1 with hq | hq
  · exact roundSolidLimit_sourceChild_inner k j q hq
  · exact roundSolidLimit_sourceChild_outer k j q hq

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_L_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit_outer
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_child_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_outer_radius
#print axioms RicciVerification.Grushin.Wu.roundSolidAsAnnulus_outer_parameter
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_outer_parameter
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_sourceChild_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_sourceChild
