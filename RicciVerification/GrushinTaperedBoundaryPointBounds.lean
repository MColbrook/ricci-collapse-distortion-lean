module

public import RicciVerification.GrushinSquarePointLabelFamilyBounds

/-! Actual joint metric bound for the original tapered horizontal boundary.
Both the changing label width and the movement of the physical axis are paid. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iTaperedBoundaryLabel iTaperedSquareSphereHomeomorph originalHorizontalPoint

 theorem iTaperedBoundaryPoint_joint {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iTaperedBoundaryPoint hη0 hη z x) (iTaperedBoundaryPoint hη0 hη w y)≤
      160000000*dist x y+800000000*dist z w := by
  unfold iTaperedBoundaryPoint
  exact horizontalSquarePoint_label_family_joint
    (fun z => iTaperedPhysicalWidth η z)
    (fun z => (iTaperedPhysicalWidth_bounds hη z.property).2)
    (iTaperedBoundaryLabel hη0 hη) (iTaperedBoundaryLabel_joint hη0 hη) z w x y

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint_joint
