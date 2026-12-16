module

public import RicciVerification.GrushinSingleChildKernels
public import RicciVerification.GrushinVerticalFaceSlices

/-! True whole-slice kernel balls on both sides of actual vertical-tangent
faces. The actual entire slice is first localized to the correct child.
The normalized level is then near that child's real entry or exit, and
finite original frame certificates select the correct complete model.
The global zero-label axis is used throughout, including endcaps and r0. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iChildSectionLevel_near_entry_range_99 (j : Fin 49) {r z : ℝ}
    (hnear : |z-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)|≤r/700)
    (hside : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)≤z) :
    0≤ iChildSectionLevel (99/100) j z ∧ iChildSectionLevel (99/100) j z≤(7/99)*r := by
  rw [iChildSectionLevel_entry_offset (δ:=99/100) (by norm_num) (by norm_num)]
  constructor
  · nlinarith only [hside]
  · nlinarith only [(abs_le.mp hnear).2]

 theorem iChildSectionLevel_near_exit_range_99 (j : Fin 49) {r z : ℝ}
    (hnear : |z-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)|≤r/700)
    (hside : z≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)) :
    iChildSectionTopLevel j-(7/99)*r≤ iChildSectionLevel (99/100) j z ∧
      iChildSectionLevel (99/100) j z≤ iChildSectionTopLevel j := by
  rw [iChildSectionLevel_exit_offset (δ:=99/100) (by norm_num) (by norm_num)]
  unfold iChildSectionTopLevel
  constructor
  · nlinarith only [(abs_le.mp hnear).1]
  · nlinarith only [hside]

 theorem uncenteredOriginalHorizontalSection_near_vertical_entry_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (z : HorizontalLevel)
    (hk : gridCoord (iIntegerFaceTangent (iChildEntryFace j)) 2=1)
    (hnear : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)|≤r/700)
    (hside : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)≤(z : ℝ))
    {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈uncenteredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ c (uncenteredOriginalHorizontalSection (r/7) z) := by
  have hnear' : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)|≤(r/7)/100 := by
    simpa only [show (r/7)/100=r/700 by ring] using hnear
  have hr' : r/7≤3/7 := by linarith only [hr]
  have he := uncenteredOriginalHorizontalSection_eq_child_near_vertical_entry hr' z j hk hnear' hside
  rw [show 7*(r/7)=r by ring] at he
  rw [he]
  have hlabel := horizontalAxisParameter_mem_label (div_nonneg hr0 (by norm_num : (0 : ℝ)≤7)) z
  have hstrip := iMixedParameterHeight_near_vertical_entry_mem_strip_99 (horizontalAxisParameter z) j hr'
    hlabel.1 hlabel.2 hk (by rw [horizontalAxisParameter_height];exact hnear')
    (by rw [horizontalAxisParameter_height];exact hside)
  have hc : iPhysicalHeightCode j=2 := (source_i_child_vertical_face_codes j).1.1 hk
  have hlevel := iChildSectionLevel_near_entry_range_99 j hnear hside
  by_cases hj : UnitStraight iCoreVertices j
  · exact iDeformedChildSection_straightZ_kernel_at_axis hr0 hr j z hj hc hstrip hlevel.1
      (by nlinarith only [hlevel.2,hr]) hd
  · rw [originalHorizontalPoint_zero_child_verticalZ j z hj hc hstrip] at hd
    exact iDeformedChildSection_verticalZ_kernel hr0 hr j hj hc z hlevel.1
      (by nlinarith only [hlevel.2,hr]) hd

 theorem uncenteredOriginalHorizontalSection_near_vertical_exit_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (z : HorizontalLevel)
    (hk : gridCoord (iIntegerFaceTangent (iChildExitFace j)) 2=1)
    (hnear : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)|≤r/700)
    (hside : (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j))
    {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈uncenteredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ c (uncenteredOriginalHorizontalSection (r/7) z) := by
  have hnear' : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)|≤(r/7)/100 := by
    simpa only [show (r/7)/100=r/700 by ring] using hnear
  have hr' : r/7≤3/7 := by linarith only [hr]
  have he := uncenteredOriginalHorizontalSection_eq_child_near_vertical_exit hr' z j hk hnear' hside
  rw [show 7*(r/7)=r by ring] at he
  rw [he]
  have hlabel := horizontalAxisParameter_mem_label (div_nonneg hr0 (by norm_num : (0 : ℝ)≤7)) z
  have hstrip := iMixedParameterHeight_near_vertical_exit_mem_strip_99 (horizontalAxisParameter z) j hr'
    hlabel.1 hlabel.2 hk (by rw [horizontalAxisParameter_height];exact hnear')
    (by rw [horizontalAxisParameter_height];exact hside)
  have hc := (source_i_child_vertical_face_codes j).2.1 hk
  have hlevel := iChildSectionLevel_near_exit_range_99 j hnear hside
  by_cases hj : UnitStraight iCoreVertices j
  · have hc2 : iPhysicalHeightCode j=2 := by simpa only [ite_eq_left hj] using hc
    have htop : iChildSectionTopLevel j=7*(1+7/99) := by
      norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc2]
    rw [htop] at hlevel
    exact iDeformedChildSection_straightZ_kernel_at_axis hr0 hr j z hj hc2 hstrip
      (by nlinarith only [hlevel.1,hr]) hlevel.2 hd
  · have hc1 : iPhysicalHeightCode j=1 := by simpa only [ite_eq_right hj] using hc
    have htop : iChildSectionTopLevel j=7+(7/99)*(7/2) := by
      norm_num [iChildSectionTopLevel,iChildReferenceVerticalSpan,hj,hc1]
    rw [htop] at hlevel
    rw [originalHorizontalPoint_zero_child_verticalY j z hj hc1 hstrip] at hd
    exact iDeformedChildSection_verticalY_kernel hr0 hr j hj hc1 z
      (by nlinarith only [hlevel.1,hr]) hlevel.2 hd

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iChildSectionLevel_near_entry_range_99
#print axioms RicciVerification.Grushin.Wu.iChildSectionLevel_near_exit_range_99
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_near_vertical_entry_kernel
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_near_vertical_exit_kernel
