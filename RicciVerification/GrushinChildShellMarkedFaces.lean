module

public import RicciVerification.GrushinOriginalChildBoundaryMaps

/-! Actual child maps on the ENTIRE original outer surface and both cap
annuli are original strip maps at their actual marked chart coordinates.
The canonical sourceToStrip inverse is reused. These identities pay full
annular seam data; they do not fill the inner cap disks. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lQuarterFiniteRoundShellHomeomorph

 theorem stripToSource_sourceToStrip_point (j : Fin 49) (q : UnitSpace) :
    stripToSource j (sourceToStrip j q)=q :=
    (stripCoordinateHomeomorph j).apply_symm_apply q

 def roundChartStripParameter (j : Fin 49) (q : roundAnnulusCylinder) : parameterStrip j :=
    ⟨sourceToStrip j (markedStraightAnnulusMap (q : UnitSpace)),by
      apply (mem_parameterStrip_iff j _).mpr
      rw [stripToSource_sourceToStrip_point]
      exact markedStraightAnnulusMap_mem_parent q⟩

 theorem roundChartStripParameter_apply (j : Fin 49) (q : roundAnnulusCylinder) :
    (roundChartStripParameter j q : UnitSpace)=sourceToStrip j (markedStraightAnnulusMap (q : UnitSpace)) := rfl

 theorem stripToSource_roundChartStripParameter (j : Fin 49) (q : roundAnnulusCylinder) :
    stripToSource j (roundChartStripParameter j q : UnitSpace)=markedStraightAnnulusMap (q : UnitSpace) := by
  rw [roundChartStripParameter_apply,stripToSource_sourceToStrip_point]

 theorem iStripMap_roundChartStripParameter (j : Fin 49) (q : roundAnnulusCylinder) :
    iStripMap j (roundChartStripParameter j q : UnitSpace)=
      iChildMap j (if UnitStraight iCoreVertices j then
        quarterInput (iChildTwist j) (markedStraightAnnulusMap (q : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (iChildTwist j) (q : UnitSpace))) := by
  unfold iStripMap
  rw [stripToSource_roundChartStripParameter]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [hs,ite_true]
  · simp only [hs,ite_false,lMarkedRoundAnnulusMap,markedStraightAnnulusMap_quarterInput]

 theorem iChildFiniteRoundShellPoint_marked_faces (j : Fin 49) (q : roundAnnulusCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1 ∨ (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=1) :
    iChildFiniteRoundShellPoint j q=iStripMap j (roundChartStripParameter j q : UnitSpace) := by
  have hI : (iFiniteRoundShellHomeomorph q : UnitSpace)=markedStraightAnnulusMap (q : UnitSpace) :=
    hq.elim (iFiniteRoundShellHomeomorph_outer q) (iFiniteRoundShellHomeomorph_cap q)
  have hL : (lQuarterFiniteRoundShellHomeomorph (iChildTwist j) q : UnitSpace)=
      lMarkedRoundAnnulusMap (quarterInput (iChildTwist j) (q : UnitSpace)) :=
    hq.elim (lQuarterFiniteRoundShellHomeomorph_outer (iChildTwist j) q)
      (lQuarterFiniteRoundShellHomeomorph_cap (iChildTwist j) q)
  rw [iStripMap_roundChartStripParameter]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [iChildFiniteRoundShellPoint,hs,ite_true]
    rw [hI]
  · simp only [iChildFiniteRoundShellPoint,hs,ite_false]
    rw [hL]

 theorem lStripMap_roundChartStripParameter (j : Fin 49) (q : roundAnnulusCylinder) :
    lStripMap j (roundChartStripParameter j q : UnitSpace)=
      lChildMap j (if UnitStraight lCoreVertices j then
        quarterInput (lChildTwist j) (markedStraightAnnulusMap (q : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (lChildTwist j) (q : UnitSpace))) := by
  unfold lStripMap
  rw [stripToSource_roundChartStripParameter]
  by_cases hs : UnitStraight lCoreVertices j
  · simp only [hs,ite_true]
  · simp only [hs,ite_false,lMarkedRoundAnnulusMap,markedStraightAnnulusMap_quarterInput]

 theorem lChildFiniteRoundShellPoint_marked_faces (j : Fin 49) (q : roundAnnulusCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1 ∨ (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=1) :
    lChildFiniteRoundShellPoint j q=lStripMap j (roundChartStripParameter j q : UnitSpace) := by
  have hI : (iFiniteRoundShellHomeomorph q : UnitSpace)=markedStraightAnnulusMap (q : UnitSpace) :=
    hq.elim (iFiniteRoundShellHomeomorph_outer q) (iFiniteRoundShellHomeomorph_cap q)
  have hL : (lQuarterFiniteRoundShellHomeomorph (lChildTwist j) q : UnitSpace)=
      lMarkedRoundAnnulusMap (quarterInput (lChildTwist j) (q : UnitSpace)) :=
    hq.elim (lQuarterFiniteRoundShellHomeomorph_outer (lChildTwist j) q)
      (lQuarterFiniteRoundShellHomeomorph_cap (lChildTwist j) q)
  rw [lStripMap_roundChartStripParameter]
  by_cases hs : UnitStraight lCoreVertices j
  · simp only [lChildFiniteRoundShellPoint,hs,ite_true]
    rw [hI]
  · simp only [lChildFiniteRoundShellPoint,hs,ite_false]
    rw [hL]


end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.stripToSource_sourceToStrip_point
#print axioms RicciVerification.Grushin.Wu.roundChartStripParameter
#print axioms RicciVerification.Grushin.Wu.roundChartStripParameter_apply
#print axioms RicciVerification.Grushin.Wu.stripToSource_roundChartStripParameter
#print axioms RicciVerification.Grushin.Wu.iStripMap_roundChartStripParameter
#print axioms RicciVerification.Grushin.Wu.iChildFiniteRoundShellPoint_marked_faces
#print axioms RicciVerification.Grushin.Wu.lStripMap_roundChartStripParameter
#print axioms RicciVerification.Grushin.Wu.lChildFiniteRoundShellPoint_marked_faces
