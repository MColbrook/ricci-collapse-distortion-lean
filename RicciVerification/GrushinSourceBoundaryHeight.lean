module

public import RicciVerification.GrushinTaperedSourceBoundaryParameters

/-! Physical mixed height of each tapered boundary point retaining its
ORIGINAL source time7*z. The two closed source stubs have exact formulas;
in the middle the transverse label is constant, giving the strict99/100
secant from the actual original tube. Global height inversion is separate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def iSourceBoundaryHeight {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) : ℝ :=
    iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num)
      (iSourceTaperedBoundaryParameter hη0 hη z x)

 theorem iSourceBoundaryHeight_first_stub {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) (hz : 7*(z : ℝ)≤1) :
    iSourceBoundaryHeight hη0 hη z x=(53/50)*(z : ℝ) := by
  have h := iMixedParameterHeight_first_stub (δ:=99/100) (by norm_num) (by norm_num)
    (iSourceTaperedBoundaryParameter hη0 hη z x) (by rw [iSourceTaperedBoundaryParameter_height];exact hz)
  rw [iSourceTaperedBoundaryParameter_height] at h
  exact h.trans (by ring)

 theorem iSourceBoundaryHeight_last_stub {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) (hz : 48≤7*(z : ℝ)) :
    iSourceBoundaryHeight hη0 hη z x=7-(53/50)*(7-(z : ℝ)) := by
  have h := iMixedParameterHeight_last_stub (δ:=99/100) (by norm_num) (by norm_num)
    (iSourceTaperedBoundaryParameter hη0 hη z x) (by rw [iSourceTaperedBoundaryParameter_height];exact hz)
  rw [iSourceTaperedBoundaryParameter_height] at h
  exact h.trans (by ring)

 theorem iSourceBoundaryHeight_zero {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (x : sphere (0 : CrossSpace) 1) : iSourceBoundaryHeight hη0 hη ⟨0,by norm_num⟩ x=0 := by
  have h := iSourceBoundaryHeight_first_stub hη0 hη ⟨0,by norm_num⟩ x (by norm_num)
  simpa only [Subtype.coe_mk,mul_zero] using h

 theorem iSourceBoundaryHeight_top {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (x : sphere (0 : CrossSpace) 1) : iSourceBoundaryHeight hη0 hη ⟨7,by norm_num⟩ x=7 := by
  have h := iSourceBoundaryHeight_last_stub hη0 hη ⟨7,by norm_num⟩ x (by norm_num)
  simpa only [Subtype.coe_mk,sub_self,mul_zero,sub_zero] using h

 theorem iSourceBoundaryHeight_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    iSourceBoundaryHeight hη0 hη (horizontalLevelReflection z) x=7-iSourceBoundaryHeight hη0 hη z x := by
  unfold iSourceBoundaryHeight
  rw [iSourceTaperedBoundaryParameter_reflection]
  exact iMixedParameterHeight_reflection (δ:=99/100) (by norm_num) (by norm_num) _

 theorem iSourceBoundaryHeight_middle_secant {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z w : HorizontalLevel) (x : sphere (0 : CrossSpace) 1)
    (hz : 1≤7*(z : ℝ)) (hw : 7*(w : ℝ)≤48) (hzw : (z : ℝ)≤(w : ℝ)) :
    (99/100)*((w : ℝ)-(z : ℝ))≤ iSourceBoundaryHeight hη0 hη w x-iSourceBoundaryHeight hη0 hη z x := by
  have hz1 : 7*(z : ℝ)≤48 := by linarith only [hw,hzw]
  have hw0 : 1≤7*(w : ℝ) := by linarith only [hz,hzw]
  have he : crossCoordinates (iSourceTaperedBoundaryParameter hη0 hη z x : UnitSpace)=
      crossCoordinates (iSourceTaperedBoundaryParameter hη0 hη w x : UnitSpace) := by
    rw [iSourceTaperedBoundaryParameter_cross,iSourceTaperedBoundaryParameter_cross,
      iTaperedSourceWidth_middle η hz hz1,iTaperedSourceWidth_middle η hw0 hw]
  have h0 : (iSourceTaperedBoundaryParameter hη0 hη z x : UnitSpace) 0=
      (iSourceTaperedBoundaryParameter hη0 hη w x : UnitSpace) 0 := congrArg (fun p : CrossSpace => p 0) he
  have h1 : (iSourceTaperedBoundaryParameter hη0 hη z x : UnitSpace) 1=
      (iSourceTaperedBoundaryParameter hη0 hη w x : UnitSpace) 1 := congrArg (fun p : CrossSpace => p 1) he
  have h2 : (iSourceTaperedBoundaryParameter hη0 hη z x : UnitSpace) 2≤
      (iSourceTaperedBoundaryParameter hη0 hη w x : UnitSpace) 2 := by
    rw [iSourceTaperedBoundaryParameter_height,iSourceTaperedBoundaryParameter_height]
    linarith only [hzw]
  have h := iMixedParameterHeight_secant (δ:=99/100) (by norm_num) (by norm_num) h0 h1 h2
  rw [iSourceTaperedBoundaryParameter_height,iSourceTaperedBoundaryParameter_height] at h
  change (99/100)*((w : ℝ)-(z : ℝ))≤
    iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (iSourceTaperedBoundaryParameter hη0 hη w x)-
      iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (iSourceTaperedBoundaryParameter hη0 hη z x)
  linarith only [h]

 theorem iSourceBoundaryHeight_joint {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    |iSourceBoundaryHeight hη0 hη z x-iSourceBoundaryHeight hη0 hη w y|≤8256*dist x y+26832*dist z w := by
  have h := (iMixedParameterHeight_lipschitz (δ:=99/100) (by norm_num) (by norm_num)).dist_le_mul
    (iSourceTaperedBoundaryParameter hη0 hη z x) (iSourceTaperedBoundaryParameter hη0 hη w y)
  have hm := mul_le_mul_of_nonneg_left (iSourceTaperedBoundaryParameter_joint hη0 hη z w x y)
    (by norm_num : (0 : ℝ)≤2064)
  exact h.trans (hm.trans_eq (by ring))

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_first_stub
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_last_stub
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_zero
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_top
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_reflection
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_middle_secant
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_joint
