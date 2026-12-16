module

public import RicciVerification.GrushinFiniteSquareShellHomeomorph

/-! EXACT end caps only: the actual tapered inner section is the original
square of radius3/7, its moving axis vanishes, and its radial interpolation
has exactly the original source annulus radius. This is not a claim of
constant width or Euclidean identity throughout the adjacent end stubs. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 theorem iShellCap_isStub (z : HorizontalLevel) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ) := by
  rcases hz with h | h
  · left
    rw [h]
    norm_num [iOriginalStubPhysicalHeight]
  · right
    rw [h]
    norm_num [iOriginalStubPhysicalHeight]

 theorem iShellCap_axis_zero (z : HorizontalLevel) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    originalHorizontalPoint zeroLabelParameter z=0 := by
  rcases iShellCap_isStub z hz with h | h
  · rw [originalHorizontalPoint_first_stub zeroLabelParameter z h]
    ext d
    fin_cases d <;> rfl
  · rw [originalHorizontalPoint_last_stub zeroLabelParameter z h]
    ext d
    fin_cases d <;> rfl

 theorem iTaperedCenteredSection_cap_square (η : ℝ) (z : HorizontalLevel)
    (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    iTaperedCenteredSection η z=referenceSectionRectangle (3/7) (3/7) 0 := by
  have hw : iTaperedPhysicalWidth η z=(3/7 : ℝ) := by
    rcases hz with h | h <;>
      norm_num [iTaperedPhysicalWidth,iPhysicalTaperWeight,h,iOriginalStubPhysicalHeight]
  unfold iTaperedCenteredSection
  rw [hw]
  exact centeredOriginalHorizontalSection_stub_square (le_refl _) z (iShellCap_isStub z hz)

 theorem iShellParentRayPoint_cap (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1)
    (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    iShellParentRayPoint z θ=(3 : ℝ) • unitSquareDirection θ := by
  rw [iShellParentRayPoint,iShellCap_axis_zero z hz,sub_zero]

 theorem iShellInnerRayFraction_cap (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1)
    (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) : iShellInnerRayFraction z θ=(1/7 : ℝ) := by
  rw [iShellInnerRayFraction,iTaperedCenteredSection_cap_square iShellTaperWidth z hz,
    iShellParentRayPoint_cap z θ hz,referenceSquare_gauge (by norm_num : (0 : ℝ)<3/7),
    crossGauge_smul,abs_of_pos (by norm_num : (0 : ℝ)<3),unitSquareDirection_crossGauge]
  norm_num

 theorem iShellCenteredRadialPoint_cap (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hz : (z : ℝ)=0 ∨ (z : ℝ)=7) :
    iShellCenteredRadialPoint s z θ=iShellSourceSquarePoint s θ := by
  unfold iShellCenteredRadialPoint iShellRayCoefficient
  rw [iShellInnerRayFraction_cap z θ hz,iShellParentRayPoint_cap z θ hz,smul_smul]
  unfold iShellSourceSquarePoint iShellSourceSquareRadius
  congr 1
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellCap_isStub
#print axioms RicciVerification.Grushin.Wu.iShellCap_axis_zero
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_cap_square
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_cap
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_cap
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_cap
