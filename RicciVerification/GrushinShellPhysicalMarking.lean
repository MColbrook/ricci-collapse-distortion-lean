module

public import RicciVerification.GrushinShellInnerMatching
public import RicciVerification.GrushinPhysicalBoundaryMarking

/-! Lift the constructed centered shell map to actual Euclidean 3-space.
At the inner boundary this is the COMPLETE same-label point H99(C_eps(kappa
(original square-ray parameter))), with the exact chosen normalization.
At the outer boundary it is the unchanged parent square point. A literal
closed-complement identification and final undoing of H99/C_eps are not
claimed here. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint iTaperedBoundaryPoint

 theorem iShellTaperEpsilon_bounds : 0< iShellTaperEpsilon ∧ iShellTaperEpsilon≤collarInnerRadius :=
    ⟨iShellTaperChoice.2.2.2.1,iShellTaperChoice.2.2.2.2⟩

 theorem iShellTaperEpsilon_normalization : (25/24 : ℝ)*iShellTaperEpsilon=iShellTaperWidth := by
  unfold iShellTaperEpsilon
  ring

 def iShellMarkedPhysicalPoint
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) : UnitSpace :=
    let q : CrossSpace×HorizontalLevel := (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)
    joinCrossHeight (q.1+originalHorizontalPoint zeroLabelParameter q.2) (q.2 : ℝ)

 theorem iShellMarkedPhysicalPoint_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellMarkedPhysicalPoint ((⟨0,by norm_num⟩,θ),z)=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2
          (iClosedStripSystem.gluedHomeomorph
            (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace)) := by
  unfold iShellMarkedPhysicalPoint
  rw [iShellCenteredMarkedHomeomorph_inner_point]
  dsimp only
  have h := iOriginalBoundaryMark_physical_point iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 z θ
  dsimp only at h
  simpa only [iShellTaperEpsilon_normalization] using h

 theorem iShellMarkedPhysicalPoint_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellMarkedPhysicalPoint ((⟨1,by norm_num⟩,θ),z)=
      joinCrossHeight ((3 : ℝ) • unitSquareDirection θ) (z : ℝ) := by
  unfold iShellMarkedPhysicalPoint
  rw [iShellCenteredMarkedHomeomorph_outer]
  dsimp only
  rw [iShellParentRayPoint,sub_add_cancel]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellTaperEpsilon_bounds
#print axioms RicciVerification.Grushin.Wu.iShellTaperEpsilon_normalization
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_inner
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_outer
