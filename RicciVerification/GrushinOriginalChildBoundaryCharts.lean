module

public import RicciVerification.GrushinRoundChildChartCoordinates
public import RicciVerification.GrushinQuarterBentShellHomeomorph

/-! Actual original parent-inner/source-child-outer boundary identities
for EVERY original I and L child. The whole circle, every closed child
height interval and original quarter twists are retained. The bend is
applied after the reference quarter turn; target child translations are
not commuted through that turn. No recursive gluing is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem iFiniteRoundShellHomeomorph_child_outer (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (iFiniteRoundShellHomeomorph (roundSourceChildBoundaryParameter j s θ) : UnitSpace)=
      iChildMap j (if UnitStraight iCoreVertices j then
        quarterInput (iChildTwist j) (markedStraightAnnulusMap (roundOuterCylinderParameter s θ : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (iChildTwist j) (roundOuterCylinderParameter s θ : UnitSpace))) := by
  rw [roundSourceChildBoundaryParameter,iFiniteRoundShellHomeomorph_inner]
  let p : parameterCylinder := squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _)
    (roundSourceChildOriginalHeight j s) (iRoundShellCornerDirection θ)
  have hp : (p : UnitSpace)∈parameterStrip j :=
    squareRayCylinderParameter_child_mem_strip j s (iRoundShellCornerDirection θ)
  change (iClosedStripSystem.gluedHomeomorph p : UnitSpace)=_
  rw [iClosedStripSystem_glued_apply j p hp]
  unfold iStripMap
  change iChildMap j (if UnitStraight iCoreVertices j then quarterInput (iChildTwist j)
      (stripToSource j (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _)
        (roundSourceChildOriginalHeight j s) (iRoundShellCornerDirection θ) : UnitSpace))
    else lBend (quarterInput (iChildTwist j)
      (stripToSource j (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _)
        (roundSourceChildOriginalHeight j s) (iRoundShellCornerDirection θ) : UnitSpace))))=_
  rw [stripToSource_squareRay_child_chart]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [hs,ite_true]
  · simp only [hs,ite_false,lMarkedRoundAnnulusMap,markedStraightAnnulusMap_quarterInput]

 theorem lFiniteRoundShellHomeomorph_child_outer (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (lFiniteRoundShellHomeomorph (roundSourceChildBoundaryParameter j s θ) : UnitSpace)=
      lChildMap j (if UnitStraight lCoreVertices j then
        quarterInput (lChildTwist j) (markedStraightAnnulusMap (roundOuterCylinderParameter s θ : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (lChildTwist j) (roundOuterCylinderParameter s θ : UnitSpace))) := by
  rw [roundSourceChildBoundaryParameter,lFiniteRoundShellHomeomorph_inner]
  let p : parameterCylinder := squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _)
    (roundSourceChildOriginalHeight j s) (iRoundShellCornerDirection θ)
  have hp : (p : UnitSpace)∈parameterStrip j :=
    squareRayCylinderParameter_child_mem_strip j s (iRoundShellCornerDirection θ)
  change (lClosedStripSystem.gluedHomeomorph p : UnitSpace)=_
  rw [lClosedStripSystem_glued_apply j p hp]
  unfold lStripMap
  change lChildMap j (if UnitStraight lCoreVertices j then quarterInput (lChildTwist j)
      (stripToSource j (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _)
        (roundSourceChildOriginalHeight j s) (iRoundShellCornerDirection θ) : UnitSpace))
    else lBend (quarterInput (lChildTwist j)
      (stripToSource j (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _)
        (roundSourceChildOriginalHeight j s) (iRoundShellCornerDirection θ) : UnitSpace))))=_
  rw [stripToSource_squareRay_child_chart]
  by_cases hs : UnitStraight lCoreVertices j
  · simp only [hs,ite_true]
  · simp only [hs,ite_false,lMarkedRoundAnnulusMap,markedStraightAnnulusMap_quarterInput]


end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_child_outer
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_child_outer
