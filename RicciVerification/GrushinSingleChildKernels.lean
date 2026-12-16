module

public import RicciVerification.GrushinChildAxisCenters
public import RicciVerification.GrushinChildFaceLevels
public import RicciVerification.GrushinStraightChildSections

/-! True physical kernel balls at the actual GLOBAL zero-label axis for
all original single-child types. The complete inward face margins imply
each model's specific full-height domain. Between the actual face bands,
the ENTIRE actual horizontal slice equals that child, before applying its
kernel. This is not yet an exhaustive all-height classification. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iDeformedChildSection_straightY_kernel_at_axis {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (z : HorizontalLevel) (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j)
    (hlow : (7/99)*r≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z+(7/99)*r≤7)
    {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈iDeformedChildSection j r z ∧ StarConvex ℝ c (iDeformedChildSection j r z) := by
  rw [iDeformedChildSection_straightY hr j hj hc z hlow hhigh]
  apply iChildPlaneAffine_kernel_ball j (ρ:=(7/99)*r/100)
  · intro x hx
    exact referenceSectionRectangle_kernel (by nlinarith only [hr0]) (by nlinarith only [hr0]) hx
  · rw [originalHorizontalPoint_zero_child_straightY j z hj hc hstrip] at hd
    simpa only [show ((7/99 : ℝ)*r/100)/7=r/9900 by ring] using hd

 theorem iDeformedChildSection_straightZ_kernel_at_axis {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (z : HorizontalLevel) (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j)
    (hlow : 0≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z≤7*(1+7/99))
    {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈iDeformedChildSection j r z ∧ StarConvex ℝ c (iDeformedChildSection j r z) := by
  rw [iDeformedChildSection_straightZ hr j hj hc z hlow hhigh]
  apply iChildPlaneAffine_kernel_ball j (ρ:=(7/99)*r/100)
  · intro x hx
    exact referenceSectionRectangle_kernel (by nlinarith only [hr0]) (by nlinarith only [hr0]) hx
  · rw [originalHorizontalPoint_zero_child_straightZ j z hj hc hstrip] at hd
    simpa only [show ((7/99 : ℝ)*r/100)/7=r/9900 by ring] using hd

 theorem iDeformedChildSection_interior_kernel_at_axis {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (z : HorizontalLevel) (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j)
    (hlow : (7/99)*r≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z≤ iChildSectionTopLevel j-(7/99)*r)
    {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈iDeformedChildSection j r z ∧ StarConvex ℝ c (iDeformedChildSection j r z) := by
  have hm : 0≤(7/99)*r := mul_nonneg (by norm_num) hr0
  by_cases hj : UnitStraight iCoreVertices j
  · rcases source_i_straight_height_code j hj with hc | hc
    · have htop : iChildSectionTopLevel j=7 := by
        norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc]
      rw [htop] at hhigh
      exact iDeformedChildSection_straightY_kernel_at_axis hr0 hr j z hj hc hstrip hlow
        (by linarith only [hhigh]) hd
    · have htop : iChildSectionTopLevel j=7*(1+7/99) := by
        norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc]
      rw [htop] at hhigh
      exact iDeformedChildSection_straightZ_kernel_at_axis hr0 hr j z hj hc hstrip
        (by linarith only [hlow,hm]) (by linarith only [hhigh,hm]) hd
  · have hcode : iPhysicalHeightCode j=0 ∨ iPhysicalHeightCode j=1 ∨ iPhysicalHeightCode j=2 := by omega
    rcases hcode with hc | hc | hc
    · have htop : iChildSectionTopLevel j=7 := by
        norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc]
      rw [htop] at hhigh
      rw [originalHorizontalPoint_zero_child_verticalX j z hj hc hstrip] at hd
      exact iDeformedChildSection_verticalX_kernel hr0 hr j hj hc z hlow (by linarith only [hhigh]) hd
    · have htop : iChildSectionTopLevel j=7+(7/99)*(7/2) := by
        norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc]
      rw [htop] at hhigh
      rw [originalHorizontalPoint_zero_child_verticalY j z hj hc hstrip] at hd
      exact iDeformedChildSection_verticalY_kernel hr0 hr j hj hc z hlow (by linarith only [hhigh,hm]) hd
    · have htop : iChildSectionTopLevel j=7+(7/99)*(7/2) := by
        norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc]
      rw [htop] at hhigh
      rw [originalHorizontalPoint_zero_child_verticalZ j z hj hc hstrip] at hd
      exact iDeformedChildSection_verticalZ_kernel hr0 hr j hj hc z (by linarith only [hlow,hm]) hhigh hd

 theorem uncenteredOriginalHorizontalSection_between_bands_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (z : HorizontalLevel)
    (hlow : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)+r/700≤(z : ℝ))
    (hhigh : (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-r/700)
    {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈uncenteredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ c (uncenteredOriginalHorizontalSection (r/7) z) := by
  have hl : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)+(r/7)/100≤(z : ℝ) := by
    simpa only [show (r/7)/100=r/700 by ring] using hlow
  have hu : (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-(r/7)/100 := by
    simpa only [show (r/7)/100=r/700 by ring] using hhigh
  have hlabel := horizontalAxisParameter_mem_label (div_nonneg hr0 (by norm_num : (0 : ℝ)≤7)) z
  have hstrip := iMixedParameterHeight_between_child_face_bands (horizontalAxisParameter z) j hlabel.1 hlabel.2
    (by rw [horizontalAxisParameter_height];exact hl) (by rw [horizontalAxisParameter_height];exact hu)
  have he := uncenteredOriginalHorizontalSection_eq_child_between_bands (by linarith : r/7≤3/7) z j hl hu
  rw [show 7*(r/7)=r by ring] at he
  rw [he]
  have hlevel := iChildSectionLevel_between_face_bands_99 j hlow hhigh
  exact iDeformedChildSection_interior_kernel_at_axis hr0 hr j z hstrip hlevel.1 hlevel.2 hd

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_straightY_kernel_at_axis
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_straightZ_kernel_at_axis
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_interior_kernel_at_axis
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_between_bands_kernel
