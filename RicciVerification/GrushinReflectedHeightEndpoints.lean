module

public import RicciVerification.GrushinReflectedHeightContraction
public import RicciVerification.GrushinStubHorizontalSections

/-! Endpoint and closed-stub facts for the actual folded height index.
The zero-time index is either the original height or its reflection;
this is the exact statement needed to contract an even angular family. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem reflectedHeightIndex_zero_cases (z : HorizontalLevel) :
    reflectedHeightIndex ⟨0,by norm_num⟩ z=z ∨
    reflectedHeightIndex ⟨0,by norm_num⟩ z=horizontalLevelReflection z := by
  by_cases hz : (z : ℝ)≤7-(z : ℝ)
  · left
    apply Subtype.ext
    change (reflectedHeightIndex ⟨0,by norm_num⟩ z : ℝ)=(z : ℝ)
    rw [reflectedHeightIndex_zero]
    exact min_eq_left hz
  · right
    apply Subtype.ext
    change (reflectedHeightIndex ⟨0,by norm_num⟩ z : ℝ)=7-(z : ℝ)
    rw [reflectedHeightIndex_zero]
    exact min_eq_right (by linarith only [hz])

 theorem reflectedHeightIndex_stub (s : AngularContractionTime) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    (reflectedHeightIndex s z : ℝ)≤ iOriginalStubPhysicalHeight := by
  apply (reflectedHeightIndex_le_folded s z).trans
  rcases hz with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith only [h])

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_zero_cases
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_stub
