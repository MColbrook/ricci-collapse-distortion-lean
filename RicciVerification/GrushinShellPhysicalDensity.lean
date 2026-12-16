module

public import RicciVerification.GrushinShellPhysicalRangeSlices
public import RicciVerification.GrushinShellRadialStrictness

/-! Density in the LITERAL parent minus the actual closed tapered tube.
Inner boundary points are approximated at the SAME physical height by
strictly positive radial time, with the explicit Euclidean bound11. This
also handles the closed cap levels; ambient3D core interior is not used. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint iShellCenteredMarkedHomeomorph iShellMarkedPhysicalPoint

 theorem iShellPositiveRadialPoint_mem_complement (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hs : 0<(s : ℝ)) :
    iShellUncenterPoint (iShellCenteredRadialPoint s z θ,z)∈
      iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 := by
  constructor
  · exact (iShellUncenterPoint_mem_iBlock_iff z _).mpr (iShellCenteredRadialPoint_mem s z θ).1
  · intro ht
    have hb := (iShellUncenterPoint_mem_actual_tube_iff z _).mpr ht
    exact iShellCenteredRadialPoint_not_mem_inner s z θ hs hb

 theorem iShellInnerRadialPoint_mem_complement_closure (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    iShellUncenterPoint (iShellCenteredRadialPoint ⟨0,by norm_num⟩ z θ,z)∈
      closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t : ℝ := min (1/2) (ε/22)
  have ht0 : 0<t := lt_min (by norm_num) (div_pos hε (by norm_num))
  have ht1 : t≤1 := (min_le_left (1/2 : ℝ) (ε/22)).trans (by norm_num)
  let s : AngularContractionTime := ⟨t,ht0.le,ht1⟩
  refine ⟨iShellUncenterPoint (iShellCenteredRadialPoint s z θ,z),
    iShellPositiveRadialPoint_mem_complement s z θ ht0,?_⟩
  rw [iShellUncenterPoint_same_height]
  have hd := iShellCenteredRadialPoint_time_bound ⟨0,by norm_num⟩ s z θ
  have hs : dist (⟨0,by norm_num⟩ : AngularContractionTime) s=t := by
    change |0-t|=t
    rw [zero_sub,abs_neg,abs_of_pos ht0]
  rw [hs] at hd
  have hsmall : 11*t≤ε/2 := by
    have h := min_le_right (1/2 : ℝ) (ε/22)
    change t≤ε/22 at h
    linarith only [h]
  exact hd.trans_lt (hsmall.trans_lt (by linarith only [hε]))

 theorem iShellUncenterPoint_mem_complement_closure (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) :
    iShellUncenterPoint (u,z)∈
      closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) := by
  obtain ⟨s,θ,he⟩ := iShellCenteredRadialPoint_surjective z hu
  rw [←he]
  by_cases hs : 0<(s : ℝ)
  · exact subset_closure (iShellPositiveRadialPoint_mem_complement s z θ hs)
  · have hs0 : s=(⟨0,by norm_num⟩ : AngularContractionTime) := by
      apply Subtype.ext
      exact le_antisymm (not_lt.mp hs) s.property.1
    rw [hs0]
    exact iShellInnerRadialPoint_mem_complement_closure z θ

 theorem iShellPhysicalRange_subset_complement_closure :
    range iShellMarkedPhysicalPoint⊆
      closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) := by
  rintro p ⟨a,rfl⟩
  rw [iShellMarkedPhysicalPoint_uncenter]
  exact iShellUncenterPoint_mem_complement_closure (iShellCenteredMarkedHomeomorph a).val.2
    (iShellCenteredMarkedHomeomorph a).property

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellPositiveRadialPoint_mem_complement
#print axioms RicciVerification.Grushin.Wu.iShellInnerRadialPoint_mem_complement_closure
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_mem_complement_closure
#print axioms RicciVerification.Grushin.Wu.iShellPhysicalRange_subset_complement_closure
