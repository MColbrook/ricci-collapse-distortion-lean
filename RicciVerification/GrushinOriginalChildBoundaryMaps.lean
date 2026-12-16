module

public import RicciVerification.GrushinOriginalChildBoundaryCharts

/-! Actual finite child shell point maps, using the original I map with
its twist absorbed into the target similarity for straight children, and
the appropriate source-rotated L map for bent children. Their whole outer
boundaries equal the actual original parent inner boundary. No I-shell
quarter-equivariance or recursively glued infinite map is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lQuarterFiniteRoundShellHomeomorph

 def iChildFiniteRoundShellPoint (j : Fin 49) (q : roundAnnulusCylinder) : UnitSpace :=
    iChildMap j (if UnitStraight iCoreVertices j then
      quarterInput (iChildTwist j) (iFiniteRoundShellHomeomorph q : UnitSpace)
     else (lQuarterFiniteRoundShellHomeomorph (iChildTwist j) q : UnitSpace))

 theorem iChildFiniteRoundShellPoint_outer (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (iFiniteRoundShellHomeomorph (roundSourceChildBoundaryParameter j s θ) : UnitSpace)=
      iChildFiniteRoundShellPoint j (roundOuterCylinderParameter s θ) := by
  have hn : ‖crossCoordinates (roundOuterCylinderParameter s θ : UnitSpace)‖=1 := by
    rw [roundOuterCylinderParameter_apply,crossCoordinates_joinCrossHeight]
    exact mem_sphere_zero_iff_norm.mp θ.property
  rw [iFiniteRoundShellHomeomorph_child_outer]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [iChildFiniteRoundShellPoint,hs,ite_true]
    rw [iFiniteRoundShellHomeomorph_outer _ hn]
  · simp only [iChildFiniteRoundShellPoint,hs,ite_false]
    rw [lQuarterFiniteRoundShellHomeomorph_outer _ _ hn]

 def lChildFiniteRoundShellPoint (j : Fin 49) (q : roundAnnulusCylinder) : UnitSpace :=
    lChildMap j (if UnitStraight lCoreVertices j then
      quarterInput (lChildTwist j) (iFiniteRoundShellHomeomorph q : UnitSpace)
     else (lQuarterFiniteRoundShellHomeomorph (lChildTwist j) q : UnitSpace))

 theorem lChildFiniteRoundShellPoint_outer (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (lFiniteRoundShellHomeomorph (roundSourceChildBoundaryParameter j s θ) : UnitSpace)=
      lChildFiniteRoundShellPoint j (roundOuterCylinderParameter s θ) := by
  have hn : ‖crossCoordinates (roundOuterCylinderParameter s θ : UnitSpace)‖=1 := by
    rw [roundOuterCylinderParameter_apply,crossCoordinates_joinCrossHeight]
    exact mem_sphere_zero_iff_norm.mp θ.property
  rw [lFiniteRoundShellHomeomorph_child_outer]
  by_cases hs : UnitStraight lCoreVertices j
  · simp only [lChildFiniteRoundShellPoint,hs,ite_true]
    rw [iFiniteRoundShellHomeomorph_outer _ hn]
  · simp only [lChildFiniteRoundShellPoint,hs,ite_false]
    rw [lQuarterFiniteRoundShellHomeomorph_outer _ _ hn]


end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iChildFiniteRoundShellPoint
#print axioms RicciVerification.Grushin.Wu.iChildFiniteRoundShellPoint_outer
#print axioms RicciVerification.Grushin.Wu.lChildFiniteRoundShellPoint
#print axioms RicciVerification.Grushin.Wu.lChildFiniteRoundShellPoint_outer
