module

public import RicciVerification.GrushinHorizontalHeightRegimes
public import RicciVerification.GrushinVerticalFaceKernels

/-! Unconditional common kernel balls for ALL actual horizontal slices of
the ORIGINAL restricted labelled tube at99/100. All height regimes,
including interfaces, straight/bent children and endcaps, are paid before
combination. Centering uses one actual global axis. The gauge difference
bound is consequently unconditional on slice geometry; its displayed
norm(y) factor remains. No tapered-family image, angular framing, shell
or infinite Wu embedding is asserted here. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iInterface_level_abs_of_face_band_99 (j : Fin 48) {r z : ℝ}
    (hnear : |z-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iInterfaceFaceIndex j)|≤r/700) :
    |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r := by
  rw [iInterface_level_face_offset (δ:=99/100) (by norm_num) (by norm_num)]
  simp only [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<49),
    abs_of_pos (by norm_num : (0 : ℝ)<99/100)]
  nlinarith only [hnear]

 theorem uncenteredOriginalHorizontalSection_all_heights_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) {c : CrossSpace} (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈uncenteredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ c (uncenteredOriginalHorizontalSection (r/7) z) := by
  have hr3 : r≤3 := by linarith only [hr]
  rcases originalHorizontalHeight_regimes (r/7) z with h | h | h | h
  · obtain ⟨j,hj,hnear⟩ := h
    have hn : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iInterfaceFaceIndex j)|≤r/700 := by
      simpa only [show (r/7)/100=r/700 by ring] using hnear
    exact uncenteredOriginalHorizontalSection_interface_kernel hr0 hr z j hj
      (iInterface_level_abs_of_face_band_99 j hn) hd
  · obtain ⟨j,hj,hnear,hside⟩ := h
    exact uncenteredOriginalHorizontalSection_near_vertical_entry_kernel hr0 hr3 j z hj
      (by simpa only [show (r/7)/100=r/700 by ring] using hnear) hside hd
  · obtain ⟨j,hj,hnear,hside⟩ := h
    exact uncenteredOriginalHorizontalSection_near_vertical_exit_kernel hr0 hr3 j z hj
      (by simpa only [show (r/7)/100=r/700 by ring] using hnear) hside hd
  · obtain ⟨j,hlow,hhigh⟩ := h
    exact uncenteredOriginalHorizontalSection_between_bands_kernel hr0 hr3 j z
      (by simpa only [show (r/7)/100=r/700 by ring] using hlow)
      (by simpa only [show (r/7)/100=r/700 by ring] using hhigh) hd

 theorem centeredOriginalHorizontalSection_all_heights_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) {v : CrossSpace} (hd : dist v 0≤r/9900) :
    v∈centeredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ v (centeredOriginalHorizontalSection (r/7) z) := by
  have hd' : dist (v+originalHorizontalPoint zeroLabelParameter z) (originalHorizontalPoint zeroLabelParameter z)≤r/9900 := by
    simpa only [dist_eq_norm,add_sub_cancel_right,sub_zero] using hd
  have h := uncenteredOriginalHorizontalSection_all_heights_kernel hr0 hr z hd'
  have he : horizontalSectionCenteringAffine z (v+originalHorizontalPoint zeroLabelParameter z)=v := by
    change (v+originalHorizontalPoint zeroLabelParameter z)-originalHorizontalPoint zeroLabelParameter z=v
    abel
  have hs := StarConvex.affine_image (horizontalSectionCenteringAffine z) h.2
  rw [he] at hs
  rw [centeredOriginalHorizontalSection_eq_centering_image]
  exact ⟨⟨v+originalHorizontalPoint zeroLabelParameter z,h.1,he⟩,hs⟩

 theorem centeredOriginalHorizontalSection_common_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) :
    closedBall (0 : CrossSpace) (r/9900)⊆centeredOriginalHorizontalSection (r/7) z ∧
      ∀p∈closedBall (0 : CrossSpace) (r/9900),StarConvex ℝ p (centeredOriginalHorizontalSection (r/7) z) := by
  constructor
  · intro p hp
    exact (centeredOriginalHorizontalSection_all_heights_kernel hr0 hr z (mem_closedBall.mp hp)).1
  · intro p hp
    exact (centeredOriginalHorizontalSection_all_heights_kernel hr0 hr z (mem_closedBall.mp hp)).2

 theorem centeredOriginalHorizontalSection_gauge_joint_unconditional {r : ℝ} (hr0 : 0<r) (hr : r≤7/16)
    (z w : HorizontalLevel) (x y : CrossSpace) :
    |gauge (centeredOriginalHorizontalSection (r/7) z) x-gauge (centeredOriginalHorizontalSection (r/7) w) y|≤
      ‖x-y‖/(r/9900)+((560000000*dist z w)/(r/9900))*(‖y‖/(r/9900)) := by
  apply centeredOriginalHorizontalSection_gauge_joint (r/7) (div_pos hr0 (by norm_num))
  · intro q
    exact (centeredOriginalHorizontalSection_common_kernel hr0.le hr q).1
  · intro q
    exact (centeredOriginalHorizontalSection_common_kernel hr0.le hr q).2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iInterface_level_abs_of_face_band_99
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_all_heights_kernel
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_all_heights_kernel
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_common_kernel
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_gauge_joint_unconditional
