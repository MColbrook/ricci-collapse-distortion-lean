module

public import RicciVerification.GrushinSourceBoundaryLevel
public import RicciVerification.GrushinReflectedHeightContraction

/-! Explicit original-source longitudinal correction across the shell radius.
At the inner radius it is the actual mixed boundary height; at the outer
radius it is the original source level. All fixed-direction fibres retain
a strict99/100 secant, with true physical range and exact cap endpoints.
No physical shell identification is asserted by this scalar construction. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def iShellInterpolatedHeight {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) : ℝ :=
    (s : ℝ)*(z : ℝ)+(1-(s : ℝ))*iSourceBoundaryHeight hη0 hη z θ

 theorem iShellInterpolatedHeight_inner {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedHeight hη0 hη ⟨0,by norm_num⟩ z θ=iSourceBoundaryHeight hη0 hη z θ := by
  change (0 : ℝ)*(z : ℝ)+(1-0)*iSourceBoundaryHeight hη0 hη z θ=_
  ring

 theorem iShellInterpolatedHeight_outer {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedHeight hη0 hη ⟨1,by norm_num⟩ z θ=(z : ℝ) := by
  change (1 : ℝ)*(z : ℝ)+(1-1)*iSourceBoundaryHeight hη0 hη z θ=_
  ring

 theorem iShellInterpolatedHeight_zero {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedHeight hη0 hη s ⟨0,by norm_num⟩ θ=0 := by
  unfold iShellInterpolatedHeight
  rw [iSourceBoundaryHeight_zero]
  simp only [Subtype.coe_mk,mul_zero,add_zero]

 theorem iShellInterpolatedHeight_top {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedHeight hη0 hη s ⟨7,by norm_num⟩ θ=7 := by
  unfold iShellInterpolatedHeight
  rw [iSourceBoundaryHeight_top]
  change (s : ℝ)*7+(1-(s : ℝ))*7=7
  ring

 theorem iShellInterpolatedHeight_bounds {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedHeight hη0 hη s z θ∈Icc (0 : ℝ) 7 := by
  have hb := iSourceBoundaryHeight_bounds hη0 hη z θ
  have hs : 0≤1-(s : ℝ) := by linarith only [s.property.2]
  change 0≤(s : ℝ)*(z : ℝ)+(1-(s : ℝ))*iSourceBoundaryHeight hη0 hη z θ ∧
    (s : ℝ)*(z : ℝ)+(1-(s : ℝ))*iSourceBoundaryHeight hη0 hη z θ≤7
  refine ⟨add_nonneg (mul_nonneg s.property.1 z.property.1) (mul_nonneg hs hb.1),?_⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left z.property.2 s.property.1)
    (mul_le_mul_of_nonneg_left hb.2 hs)
  nlinarith only [h]

 theorem iShellInterpolatedHeight_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedHeight hη0 hη s (horizontalLevelReflection z) θ=7-iShellInterpolatedHeight hη0 hη s z θ := by
  rw [iShellInterpolatedHeight,iShellInterpolatedHeight,iSourceBoundaryHeight_reflection]
  change (s : ℝ)*(7-(z : ℝ))+(1-(s : ℝ))*(7-iSourceBoundaryHeight hη0 hη z θ)=
    7-((s : ℝ)*(z : ℝ)+(1-(s : ℝ))*iSourceBoundaryHeight hη0 hη z θ)
  ring

 theorem iShellInterpolatedHeight_secant {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1)
    (z w : HorizontalLevel) (hzw : (z : ℝ)≤(w : ℝ)) :
    (99/100)*((w : ℝ)-(z : ℝ))≤ iShellInterpolatedHeight hη0 hη s w θ-iShellInterpolatedHeight hη0 hη s z θ := by
  have hh := iSourceBoundaryHeight_secant hη0 hη θ z w hzw
  have hs : 0≤1-(s : ℝ) := by linarith only [s.property.2]
  have hm := mul_le_mul_of_nonneg_left hh hs
  have hx := mul_nonneg s.property.1 (sub_nonneg.mpr hzw)
  unfold iShellInterpolatedHeight
  nlinarith only [hm,hx]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_inner
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_outer
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_zero
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_top
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_bounds
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_reflection
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_secant
