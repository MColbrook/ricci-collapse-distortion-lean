module

public import RicciVerification.GrushinTaperWidthHeight
public import RicciVerification.GrushinAllHorizontalKernels
public import RicciVerification.GrushinCenteredOuterRadius

/-! Actual original horizontal sections with the explicit tapered width.
The wide cap squares and small middle kernels are combined at every height.
Actual label-radius matching and the proved width slope3 pay family motion.
The displayed gauge bound retains norm(y). This family is explicit; equality
with the ambient contracted tube remains a separate image theorem. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iTaperedCenteredSection (η : ℝ) (z : HorizontalLevel) : Set CrossSpace :=
    centeredOriginalHorizontalSection (iTaperedPhysicalWidth η z) z

 theorem iTaperedPhysicalWidth_middle {η z : ℝ}
    (hl : iOriginalStubPhysicalHeight≤z) (hu : z≤7-iOriginalStubPhysicalHeight) :
    iTaperedPhysicalWidth η z=η := by
  unfold iTaperedPhysicalWidth
  rw [iPhysicalTaperWeight_middle hl hu]
  ring

 theorem iTaperedCenteredSection_isCompact (η : ℝ) (z : HorizontalLevel) :
    IsCompact (iTaperedCenteredSection η z) := centeredOriginalHorizontalSection_isCompact _ _

 theorem iTaperedCenteredSection_reflection (η : ℝ) (z : HorizontalLevel) :
    iTaperedCenteredSection η (horizontalLevelReflection z)=iTaperedCenteredSection η z := by
  change centeredOriginalHorizontalSection (iTaperedPhysicalWidth η (7-(z : ℝ))) (horizontalLevelReflection z)=_
  rw [iTaperedPhysicalWidth_reflection,centeredOriginalHorizontalSection_reflection]
  rfl

 theorem iTaperedCenteredSection_matching {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z w : HorizontalLevel) {u : CrossSpace} (hu : u∈iTaperedCenteredSection η z) :
    ∃v∈iTaperedCenteredSection η w,‖u-v‖≤800000000*dist z w := by
  have hz := iTaperedPhysicalWidth_bounds hη z.property
  have hw := iTaperedPhysicalWidth_bounds hη w.property
  obtain ⟨v,hv,hd⟩ := centeredOriginalHorizontalSection_width_height_matching
    (hη0.trans_le hz.1) (hη0.le.trans hw.1) hw.2 z w hu
  have hwidth := iTaperedPhysicalWidth_abs_sub_le hη0.le hη (z : ℝ) (w : ℝ)
  change |iTaperedPhysicalWidth η z-iTaperedPhysicalWidth η w|≤3*dist z w at hwidth
  exact ⟨v,hv,hd.trans (by nlinarith only [hwidth])⟩

 theorem iTaperedCenteredSection_kernel {η : ℝ} (hη0 : 0≤η) (hη : η≤1/16)
    (z : HorizontalLevel) {v : CrossSpace} (hv : dist v 0≤7*η/9900) :
    v∈iTaperedCenteredSection η z ∧ StarConvex ℝ v (iTaperedCenteredSection η z) := by
  have hηwide : η≤3/7 := by linarith only [hη]
  have hw := iTaperedPhysicalWidth_bounds hηwide z.property
  by_cases hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)
  · exact centeredOriginalHorizontalSection_stub_kernel hw.2 z hz
      (hv.trans (by nlinarith only [hη0,hw.1]))
  · have hl : iOriginalStubPhysicalHeight≤(z : ℝ) := (lt_of_not_ge (not_or.mp hz).1).le
    have hu : (z : ℝ)≤7-iOriginalStubPhysicalHeight := (lt_of_not_ge (not_or.mp hz).2).le
    have he := iTaperedPhysicalWidth_middle (η:=η) hl hu
    change v∈centeredOriginalHorizontalSection (iTaperedPhysicalWidth η z) z ∧
      StarConvex ℝ v (centeredOriginalHorizontalSection (iTaperedPhysicalWidth η z) z)
    rw [he]
    have h := centeredOriginalHorizontalSection_all_heights_kernel (r:=7*η)
      (by positivity) (by linarith only [hη]) z hv
    simpa only [show (7*η)/7=η by ring] using h

 theorem iTaperedCenteredSection_common_kernel {η : ℝ} (hη0 : 0≤η) (hη : η≤1/16)
    (z : HorizontalLevel) : closedBall (0 : CrossSpace) (7*η/9900)⊆iTaperedCenteredSection η z ∧
      ∀p∈closedBall (0 : CrossSpace) (7*η/9900),StarConvex ℝ p (iTaperedCenteredSection η z) := by
  constructor
  · intro p hp
    exact (iTaperedCenteredSection_kernel hη0 hη z (mem_closedBall.mp hp)).1
  · intro p hp
    exact (iTaperedCenteredSection_kernel hη0 hη z (mem_closedBall.mp hp)).2

 theorem iTaperedCenteredSection_outer {η : ℝ} (hη0 : 0≤η) (hη : η≤3/7)
    (z : HorizontalLevel) {v : CrossSpace} (hv : v∈iTaperedCenteredSection η z) :
    ‖v‖≤max (80000000*η) (6/7) := by
  have hw := iTaperedPhysicalWidth_bounds hη z.property
  by_cases hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)
  · have hv' : v∈referenceSectionRectangle (iTaperedPhysicalWidth η z) (iTaperedPhysicalWidth η z) 0 := by
      rwa [iTaperedCenteredSection,centeredOriginalHorizontalSection_stub_square hw.2 z hz] at hv
    have ho := referenceSectionRectangle_outer (hη0.trans hw.1) (le_refl _) hv'
    have he : referenceBendPlane (0,0)=(0 : CrossSpace) := by ext d;fin_cases d <;> rfl
    rw [he,dist_zero_right] at ho
    exact ho.trans ((by linarith only [hw.2] : 2*iTaperedPhysicalWidth η z≤6/7).trans (le_max_right _ _))
  · have hl : iOriginalStubPhysicalHeight≤(z : ℝ) := (lt_of_not_ge (not_or.mp hz).1).le
    have hu : (z : ℝ)≤7-iOriginalStubPhysicalHeight := (lt_of_not_ge (not_or.mp hz).2).le
    have he := iTaperedPhysicalWidth_middle (η:=η) hl hu
    change v∈centeredOriginalHorizontalSection (iTaperedPhysicalWidth η z) z at hv
    rw [he] at hv
    exact (centeredOriginalHorizontalSection_outer_radius hη0 z hv).trans (le_max_left _ _)

 theorem iTaperedCenteredSection_gauge_joint {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z w : HorizontalLevel) (x y : CrossSpace) :
    |gauge (iTaperedCenteredSection η z) x-gauge (iTaperedCenteredSection η w) y|≤
      ‖x-y‖/(7*η/9900)+((800000000*dist z w)/(7*η/9900))*(‖y‖/(7*η/9900)) := by
  apply kernelGauge_family_point_difference (iTaperedCenteredSection η)
    (div_pos (mul_pos (by norm_num) hη0) (by norm_num)) (by norm_num)
  · intro q
    exact (iTaperedCenteredSection_common_kernel hη0.le hη q).1
  · intro q
    exact (iTaperedCenteredSection_common_kernel hη0.le hη q).2
  · intro q p u hu
    exact iTaperedCenteredSection_matching hη0 (by linarith only [hη]) q p hu

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iTaperedPhysicalWidth_middle
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_isCompact
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_reflection
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_matching
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_kernel
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_common_kernel
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_outer
#print axioms RicciVerification.Grushin.Wu.iTaperedCenteredSection_gauge_joint
