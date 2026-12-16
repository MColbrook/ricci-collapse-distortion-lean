module

public import RicciVerification.GrushinSquareRadialFrontier
public import RicciVerification.GrushinSubsetFrontierHomeomorph

/-! The ACTUAL marked angular homeomorphism of every tapered original
horizontal section. The source marking is exactly the radial square map,
the middle map is the genuine SAME-LABEL original horizontal chart, and
the target is normalized by the genuine radial frontier inverse.
Reflection and cap identity concern these MAPS, not just their images.
Quantitative joint bounds and complementary shell construction are separate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iTaperedSquareRadius {η : ℝ} (hη0 : 0≤η) (hη : η≤3/7) (z : HorizontalLevel) : NNReal :=
    ⟨iTaperedPhysicalWidth η z,hη0.trans (iTaperedPhysicalWidth_bounds hη z.property).1⟩

 theorem iTaperedSquareRadius_pos {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) (z : HorizontalLevel) :
    0< iTaperedSquareRadius hη0.le hη z :=
    hη0.trans_le (iTaperedPhysicalWidth_bounds hη z.property).1

 def iTaperedSquareSphereHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜfrontier
      (referenceSectionRectangle (iTaperedPhysicalWidth η z) (iTaperedPhysicalWidth η z) 0) :=
    squareRadialSphereHomeomorph (iTaperedSquareRadius_pos hη0 hη z)

 def iTaperedBoundaryLabel {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) (z : HorizontalLevel)
    (x : sphere (0 : CrossSpace) 1) :
    referenceSectionRectangle (iTaperedPhysicalWidth η z) (iTaperedPhysicalWidth η z) 0 :=
    ⟨(iTaperedSquareSphereHomeomorph hη0 hη z x : CrossSpace),
      (referenceSectionRectangle_square_isCompact (hη0.le.trans (iTaperedPhysicalWidth_bounds hη z.property).1)).isClosed.closure_subset
        (iTaperedSquareSphereHomeomorph hη0 hη z x).property.1⟩

 theorem iTaperedBoundaryLabel_apply {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) (z : HorizontalLevel)
    (x : sphere (0 : CrossSpace) 1) :
    (iTaperedBoundaryLabel hη0 hη z x : CrossSpace)=
      (iTaperedPhysicalWidth η z/crossGauge (x : CrossSpace)) • (x : CrossSpace) :=
    squareRadialSphereHomeomorph_apply (iTaperedSquareRadius_pos hη0 hη z) x

 def iTaperedBoundaryPoint {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) (z : HorizontalLevel)
    (x : sphere (0 : CrossSpace) 1) : CrossSpace :=
    horizontalSquarePoint (iTaperedPhysicalWidth_bounds hη z.property).2 z
      (iTaperedBoundaryLabel hη0 hη z x)

 def iTaperedSectionSphereHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜfrontier (iTaperedCenteredSection η z) := by
  let ρ : NNReal := ⟨7*η/9900,by positivity⟩
  have hρ : 0<ρ := by change (0 : ℝ)<7*η/9900;positivity
  exact kernelRadialSphereHomeomorph hρ (iTaperedCenteredSection_common_kernel hη0.le hη z).1
    (iTaperedCenteredSection_common_kernel hη0.le hη z).2
    ((NormedSpace.isVonNBounded_iff ℝ).mpr (iTaperedCenteredSection_isCompact η z).isBounded)
    (iTaperedCenteredSection_isCompact η z).isClosed

 theorem iTaperedSectionSphereHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel)
    (x : sphere (0 : CrossSpace) 1) :
    (iTaperedSectionSphereHomeomorph hη0 hη z x : CrossSpace)=
      (1/gauge (iTaperedCenteredSection η z) (x : CrossSpace)) • (x : CrossSpace) :=
    kernelRadialSphereHomeomorph_apply _ _ _ _ (iTaperedCenteredSection_isCompact η z).isClosed x

 theorem iTaperedSectionSphereHomeomorph_symm_apply {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel)
    (x : frontier (iTaperedCenteredSection η z)) :
    ((iTaperedSectionSphereHomeomorph hη0 hη z).symm x : CrossSpace)=(1/‖(x : CrossSpace)‖) • (x : CrossSpace) :=
    kernelRadialSphereHomeomorph_symm_apply _ _ _ _ (iTaperedCenteredSection_isCompact η z).isClosed x

 def iOriginalAngularHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜsphere (0 : CrossSpace) 1 := by
  have hw : η≤3/7 := by linarith only [hη]
  have hb := iTaperedPhysicalWidth_bounds hw z.property
  exact ((iTaperedSquareSphereHomeomorph hη0 hw z).trans
    (closedSubsetFrontierHomeomorph
      (referenceSectionRectangle_square_isCompact (hη0.le.trans hb.1)).isClosed
      (iTaperedCenteredSection_isCompact η z).isClosed
      (horizontalSquareHomeomorph (hη0.le.trans hb.1) hb.2 z))).trans
    (iTaperedSectionSphereHomeomorph hη0 hη z).symm

 theorem iOriginalAngularHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel)
    (x : sphere (0 : CrossSpace) 1) :
    (iOriginalAngularHomeomorph hη0 hη z x : CrossSpace)=
      (1/‖iTaperedBoundaryPoint hη0 (by linarith only [hη]) z x‖) •
        iTaperedBoundaryPoint hη0 (by linarith only [hη]) z x := by
  unfold iOriginalAngularHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,iTaperedSectionSphereHomeomorph_symm_apply]
  rfl

 theorem iTaperedBoundaryPoint_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    iTaperedBoundaryPoint hη0 hη (horizontalLevelReflection z) x=iTaperedBoundaryPoint hη0 hη z x := by
  have he : (iTaperedBoundaryLabel hη0 hη (horizontalLevelReflection z) x : CrossSpace)=
      (iTaperedBoundaryLabel hη0 hη z x : CrossSpace) := by
    rw [iTaperedBoundaryLabel_apply,iTaperedBoundaryLabel_apply]
    change (iTaperedPhysicalWidth η (7-(z : ℝ))/crossGauge (x : CrossSpace)) • (x : CrossSpace)=_
    rw [iTaperedPhysicalWidth_reflection]
  have hp : horizontalSquareParameter (iTaperedPhysicalWidth_bounds hη (horizontalLevelReflection z).property).2
      (iTaperedBoundaryLabel hη0 hη (horizontalLevelReflection z) x)=
      horizontalSquareParameter (iTaperedPhysicalWidth_bounds hη z.property).2 (iTaperedBoundaryLabel hη0 hη z x) := by
    apply Subtype.ext
    ext d
    fin_cases d
    · exact congrArg (fun p : CrossSpace => p 0) he
    · exact congrArg (fun p : CrossSpace => p 1) he
    · rfl
  unfold iTaperedBoundaryPoint horizontalSquarePoint
  rw [hp,originalHorizontalPoint_reflection,originalHorizontalPoint_reflection]

 theorem iOriginalAngularHomeomorph_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel) :
    iOriginalAngularHomeomorph hη0 hη (horizontalLevelReflection z)=iOriginalAngularHomeomorph hη0 hη z := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  rw [iOriginalAngularHomeomorph_apply,iOriginalAngularHomeomorph_apply,iTaperedBoundaryPoint_reflection]

 theorem iOriginalAngularHomeomorph_stub {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    iOriginalAngularHomeomorph hη0 hη z=Homeomorph.refl _ := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  have hw : η≤3/7 := by linarith only [hη]
  have hpoint (q : parameterCylinder) : originalHorizontalPoint q z=crossCoordinates (q : UnitSpace) := by
    rcases hz with h | h
    · exact originalHorizontalPoint_first_stub q z h
    · exact originalHorizontalPoint_last_stub q z h
  have hzero : crossCoordinates (zeroLabelParameter : UnitSpace)=0 := by ext d;fin_cases d <;> rfl
  have he : iTaperedBoundaryPoint hη0 hw z x=(iTaperedBoundaryLabel hη0 hw z x : CrossSpace) := by
    unfold iTaperedBoundaryPoint horizontalSquarePoint
    rw [hpoint,hpoint,horizontalSquareParameter_cross,hzero,sub_zero]
  rw [iOriginalAngularHomeomorph_apply,he,iTaperedBoundaryLabel_apply]
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  let c := iTaperedPhysicalWidth η z/crossGauge (x : CrossSpace)
  have hc : 0<c := div_pos (hη0.trans_le (iTaperedPhysicalWidth_bounds hw z.property).1)
    (crossGauge_pos_of_norm_pos (by rw [hx];norm_num))
  have hn : ‖c • (x : CrossSpace)‖=c := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,hx,mul_one]
  change (1/‖c • (x : CrossSpace)‖) • (c • (x : CrossSpace))=(x : CrossSpace)
  rw [hn,smul_smul,div_mul_cancel₀ _ hc.ne',one_smul]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iTaperedSquareRadius
#print axioms RicciVerification.Grushin.Wu.iTaperedSquareRadius_pos
#print axioms RicciVerification.Grushin.Wu.iTaperedSquareSphereHomeomorph
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryLabel
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryLabel_apply
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint
#print axioms RicciVerification.Grushin.Wu.iTaperedSectionSphereHomeomorph
#print axioms RicciVerification.Grushin.Wu.iTaperedSectionSphereHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iTaperedSectionSphereHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint_reflection
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_reflection
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_stub
