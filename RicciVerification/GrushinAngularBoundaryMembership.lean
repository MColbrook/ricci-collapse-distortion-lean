module

public import RicciVerification.GrushinOriginalAngularHomeomorph

/-! Explicit original-square frontier supplier for actual marked boundary
points. The already checked square-chart frontier equivalence is applied
directly. This avoids unfolding the separate composite frontier homeomorphism.
The width domain remains the full positive original range eta<=3/7. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace RicciVerification.Grushin.Wu

 theorem iTaperedBoundaryPoint_frontier_from_labels {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    iTaperedBoundaryPoint hη0 hη z x∈frontier (iTaperedCenteredSection η z) := by
  have hw := iTaperedPhysicalWidth_bounds hη z.property
  have hp : (iTaperedBoundaryLabel hη0 hη z x : CrossSpace)∈frontier
      (referenceSectionRectangle (iTaperedPhysicalWidth η z) (iTaperedPhysicalWidth η z) 0) :=
    (iTaperedSquareSphereHomeomorph hη0 hη z x).property
  have h := (horizontalSquareHomeomorph_frontier_iff (hη0.le.trans hw.1) hw.2 z
    (iTaperedBoundaryLabel hη0 hη z x)).mp hp
  rw [horizontalSquareHomeomorph_apply] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint_frontier_from_labels
