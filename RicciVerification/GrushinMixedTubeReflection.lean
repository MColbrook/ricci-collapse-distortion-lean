module

public import RicciVerification.GrushinTubeReflection
public import RicciVerification.GrushinOriginalHeightHomeomorph

/-! Reflection compatibility of the actual mixed height ON THE ORIGINAL
TUBE. No symmetry of the McShane extension off that tube is assumed or
asserted. Source labels and original parameter reversal are retained. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iOriginalMonotoneHeight_tube_reflection (q : iThickCore) :
    iOriginalMonotoneHeight (iTubeReflection q)=7-iOriginalMonotoneHeight q := by
  rw [iOriginalMonotoneHeight_on,iOriginalMonotoneHeight_on]
  unfold iOriginalHeight
  rw [iOriginalTubeParameter_reflection]
  ring

 theorem iOriginalHeightHomeomorph_tube_reflection {δ : ℝ}
    (hδ0 : 0≤δ) (hδ1 : δ<1) (q : iThickCore) :
    iOriginalHeightHomeomorph hδ0 hδ1 (iTubeReflection q)=
      iBlockReflection (iOriginalHeightHomeomorph hδ0 hδ1 q) := by
  have h0 := congrArg (fun p : CrossSpace => p 0) (iOriginalHeightHomeomorph_cross hδ0 hδ1 q)
  have h1 := congrArg (fun p : CrossSpace => p 1) (iOriginalHeightHomeomorph_cross hδ0 hδ1 q)
  have hr0 := congrArg (fun p : CrossSpace => p 0)
    (iOriginalHeightHomeomorph_cross hδ0 hδ1 (iTubeReflection q))
  have hr1 := congrArg (fun p : CrossSpace => p 1)
    (iOriginalHeightHomeomorph_cross hδ0 hδ1 (iTubeReflection q))
  ext r
  fin_cases r
  · change iOriginalHeightHomeomorph hδ0 hδ1 (iTubeReflection q) 0=
      iOriginalHeightHomeomorph hδ0 hδ1 q 0
    change iOriginalHeightHomeomorph hδ0 hδ1 q 0=(q : UnitSpace) 0 at h0
    change iOriginalHeightHomeomorph hδ0 hδ1 (iTubeReflection q) 0=(iTubeReflection q : UnitSpace) 0 at hr0
    rw [hr0,h0,iTubeReflection_coe]
    rfl
  · change iOriginalHeightHomeomorph hδ0 hδ1 (iTubeReflection q) 1=
      iOriginalHeightHomeomorph hδ0 hδ1 q 1
    change iOriginalHeightHomeomorph hδ0 hδ1 q 1=(q : UnitSpace) 1 at h1
    change iOriginalHeightHomeomorph hδ0 hδ1 (iTubeReflection q) 1=(iTubeReflection q : UnitSpace) 1 at hr1
    rw [hr1,h1,iTubeReflection_coe]
    rfl
  · change iOriginalHeightHomeomorph hδ0 hδ1 (iTubeReflection q) 2=
      7-iOriginalHeightHomeomorph hδ0 hδ1 q 2
    rw [iOriginalHeightHomeomorph_tube_height,iOriginalHeightHomeomorph_tube_height,
      iOriginalTubeParameter_reflection,iTubeReflection_coe]
    change (1-δ)*(7-(q : UnitSpace) 2)+δ*(49-iOriginalTubeParameter q)/7=
      7-((1-δ)*(q : UnitSpace) 2+δ*iOriginalTubeParameter q/7)
    ring

 theorem iOriginalHeightHomeomorph_glued_reflection {δ : ℝ}
    (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iOriginalHeightHomeomorph hδ0 hδ1
      (iClosedStripSystem.gluedHomeomorph
        ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩)=
      iBlockReflection (iOriginalHeightHomeomorph hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph q)) := by
  have h := iOriginalHeightHomeomorph_tube_reflection hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph q)
  rw [iTubeReflection_coe,←iClosedStripSystem_glued_reflection] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalMonotoneHeight_tube_reflection
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_tube_reflection
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_glued_reflection
