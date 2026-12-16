module

public import RicciVerification.GrushinOriginalTaperImage
public import RicciVerification.GrushinTaperedHorizontalFamily

/-! Literal physical horizontal slices of the ACTUAL ambient-contracted
ORIGINAL tube after the height homeomorphism. The exact original-core
image and its source inverse are used in both directions. The original
source-width/physical-height bridge then pays the moving-width model.
No assumed image equality, hidden preimage or affine use of H occurs. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iActualTaperedDeformedTube {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius) : Set UnitSpace :=
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) ''
      (iTaperedPhysicalAmbient hε hεi '' iThickCore)

 theorem iActualTaperedDeformedTube_slice_iff {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (z : HorizontalLevel) (v : CrossSpace) :
    joinCrossHeight v z∈iActualTaperedDeformedTube hε hεi ↔
      v∈uncenteredOriginalHorizontalSection (iTaperedPhysicalWidth ((25/24)*ε) z) z := by
  change joinCrossHeight v z∈iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) ''
    (iTaperedPhysicalAmbient hε hεi '' iThickCore) ↔ _
  rw [iTaperedPhysicalAmbient_image_original_core hε hεi]
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,he⟩
    have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) := by
      have hh := congrArg (fun x : UnitSpace => x 2) he
      exact hh
    have hw : iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2)=iTaperedPhysicalWidth ((25/24)*ε) z := by
      rw [iTaperedSourceWidth_eq_physicalWidth,hg]
    have hlabel : q∈horizontalLabelDomain (iTaperedPhysicalWidth ((25/24)*ε) z) :=
      ⟨hq.1.trans_eq hw,hq.2.trans_eq hw⟩
    exact (uncenteredOriginalHorizontalSection_slice_iff _ z v).2 ⟨q,hlabel,he⟩
  · intro hv
    obtain ⟨q,hq,he⟩ := (uncenteredOriginalHorizontalSection_slice_iff _ z v).1 hv
    have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) := by
      have hh := congrArg (fun x : UnitSpace => x 2) he
      exact hh
    have hw : iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2)=iTaperedPhysicalWidth ((25/24)*ε) z := by
      rw [iTaperedSourceWidth_eq_physicalWidth,hg]
    have hlabel : q∈iOriginalTaperLabelDomain ((25/24)*ε) := by
      change |(q : UnitSpace) 0|≤ iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2) ∧
        |(q : UnitSpace) 1|≤ iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2)
      rw [hw]
      exact hq
    exact ⟨iClosedStripSystem.gluedHomeomorph q,⟨q,hlabel,rfl⟩,he⟩

 theorem iTaperedCenteredSection_actual_slice_iff {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (z : HorizontalLevel) (u : CrossSpace) :
    u∈iTaperedCenteredSection ((25/24)*ε) z ↔
      joinCrossHeight (u+originalHorizontalPoint zeroLabelParameter z) z∈iActualTaperedDeformedTube hε hεi := by
  rw [iActualTaperedDeformedTube_slice_iff,uncenteredOriginalHorizontalSection_slice_iff]
  exact centeredOriginalHorizontalSection_slice_iff _ z u

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iActualTaperedDeformedTube_slice_iff
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_actual_slice_iff
