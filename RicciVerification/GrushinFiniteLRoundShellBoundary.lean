module

public import RicciVerification.GrushinFiniteLRoundShellHomeomorph
public import RicciVerification.GrushinMarkedRoundParentFrontier

/-! Pointwise agreement of the ORIGINAL finite L shell map with the
original marked L parent chart on its ENTIRE outer lateral boundary and
both full cap annuli. The chart retains the pi/4 corner rotation and
canonical parent bend. No identity on filled inner cap disks is asserted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph
  lOriginalShellTransferHomeomorph

 def lMarkedRoundAnnulusMap (q : UnitSpace) : UnitSpace := lBend (markedStraightAnnulusMap q)

 theorem lFiniteRoundShellHomeomorph_outer (q : roundAnnulusCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    (lFiniteRoundShellHomeomorph q : UnitSpace)=lMarkedRoundAnnulusMap (q : UnitSpace) := by
  have hf : (iFiniteRoundShellHomeomorph q : UnitSpace)∈frontier iBlock := by
    rw [iFiniteRoundShellHomeomorph_outer q hq]
    exact markedStraightAnnulusMap_outer_frontier q hq
  rw [lFiniteRoundShellHomeomorph_apply,lOriginalShellTransferHomeomorph_frontier _ hf,
    iFiniteRoundShellHomeomorph_outer q hq]
  rfl

 theorem lFiniteRoundShellHomeomorph_cap (q : roundAnnulusCylinder)
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=1) :
    (lFiniteRoundShellHomeomorph q : UnitSpace)=lMarkedRoundAnnulusMap (q : UnitSpace) := by
  have hf : (iFiniteRoundShellHomeomorph q : UnitSpace)∈frontier iBlock := by
    rw [iFiniteRoundShellHomeomorph_cap q hq]
    exact markedStraightAnnulusMap_cap_frontier q hq
  rw [lFiniteRoundShellHomeomorph_apply,lOriginalShellTransferHomeomorph_frontier _ hf,
    iFiniteRoundShellHomeomorph_cap q hq]
  rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lMarkedRoundAnnulusMap
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_outer
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_cap
