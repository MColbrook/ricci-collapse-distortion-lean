module

public import RicciVerification.GrushinShellRadialAngleRecovery

/-! Actual joint inverse bounds for radial coordinates. The time estimate
uses the uniform denominator 1-innerFraction >= 1/2. The final inverse is
that of the proved equivalence onto the actual slice, also across heights. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint iParentAngularHomeomorph

 theorem unitRayInterpolation_lower {s t l k : ℝ} (ht : t∈Icc (0 : ℝ) 1)
    (hl : l≤1/2) :
    |s-t|≤2*(|(1-s)*l+s-((1-t)*k+t)|+|l-k|) := by
  have hd : 0≤1-l := by linarith only [hl]
  have hh : (1/2 : ℝ)≤1-l := by linarith only [hl]
  have ht1 : |1-t|≤1 := abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have he : (s-t)*(1-l)=((1-s)*l+s-((1-t)*k+t))-(1-t)*(l-k) := by ring
  have hb : |s-t| *(1-l)≤|(1-s)*l+s-((1-t)*k+t)|+|l-k| := by
    calc
      _ = |(s-t)*(1-l)| := by rw [abs_mul,abs_of_nonneg hd]
      _ = |((1-s)*l+s-((1-t)*k+t))+(-((1-t)*(l-k)))| := by rw [he];rfl
      _ ≤ |(1-s)*l+s-((1-t)*k+t)|+|-((1-t)*(l-k))| := abs_add_le _ _
      _ = |(1-s)*l+s-((1-t)*k+t)|+|1-t| * |l-k| := by rw [abs_neg,abs_mul]
      _ ≤ |(1-s)*l+s-((1-t)*k+t)|+1*|l-k| :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_left hh (abs_nonneg (s-t))
  linarith only [hb,hm]

 theorem iShellRadialTime_recovery_joint (s t : AngularContractionTime) (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist s t≤(10 : ℝ) ^ 61*
      (dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+dist z w) := by
  have h := unitRayInterpolation_lower (s:=(s : ℝ)) (t:=(t : ℝ))
    (l:=iShellInnerRayFraction z θ) (k:=iShellInnerRayFraction w ψ)
    t.property (iShellInnerRayFraction_bounds z θ).2
  change dist s t≤2*(|iShellRayCoefficient s z θ-iShellRayCoefficient t w ψ|+
    |iShellInnerRayFraction z θ-iShellInnerRayFraction w ψ|) at h
  have hcoef := iShellRayCoefficient_recovery_joint s t z w θ ψ
  have hfrac := iShellInnerRayFraction_joint z w θ ψ
  have hangle := iShellRadialAngle_recovery_joint s t z w θ ψ
  have h1 : 0≤dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ) := dist_nonneg
  have h2 : 0≤dist z w := dist_nonneg
  norm_num at hcoef hfrac hangle ⊢
  linarith only [h,hcoef,hfrac,hangle,h1,h2]

 theorem iShellCenteredRadialPoint_lower_joint (s t : AngularContractionTime) (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist (s,θ) (t,ψ)≤(10 : ℝ) ^ 62*
      (dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+dist z w) := by
  have hs := iShellRadialTime_recovery_joint s t z w θ ψ
  have hθ := iShellRadialAngle_recovery_joint s t z w θ ψ
  have hnonneg : 0≤dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+dist z w :=
    add_nonneg dist_nonneg dist_nonneg
  change max (dist s t) (dist θ ψ)≤_
  apply max_le
  · exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ) ^ 61≤(10 : ℝ) ^ 62) hnonneg)
  · exact hθ.trans (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ) ^ 18≤(10 : ℝ) ^ 62) hnonneg)

 theorem iShellRadialEquiv_inverse_joint (z w : HorizontalLevel)
    (u : iShellCenteredSlice z) (v : iShellCenteredSlice w) :
    dist ((iShellRadialEquiv z).symm u) ((iShellRadialEquiv w).symm v)≤
      (10 : ℝ) ^ 62*(dist (u : CrossSpace) (v : CrossSpace)+dist z w) := by
  let a := (iShellRadialEquiv z).symm u
  let b := (iShellRadialEquiv w).symm v
  have hu : iShellCenteredRadialPoint a.1 z a.2=(u : CrossSpace) := by
    have he := congrArg (fun x : iShellCenteredSlice z => (x : CrossSpace))
      ((iShellRadialEquiv z).apply_symm_apply u)
    simpa only [a,iShellRadialEquiv_apply] using he
  have hv : iShellCenteredRadialPoint b.1 w b.2=(v : CrossSpace) := by
    have he := congrArg (fun x : iShellCenteredSlice w => (x : CrossSpace))
      ((iShellRadialEquiv w).apply_symm_apply v)
    simpa only [b,iShellRadialEquiv_apply] using he
  have h := iShellCenteredRadialPoint_lower_joint a.1 b.1 z w a.2 b.2
  rw [hu,hv] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unitRayInterpolation_lower
#print axioms RicciVerification.Grushin.Wu.iShellRadialTime_recovery_joint
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_lower_joint
#print axioms RicciVerification.Grushin.Wu.iShellRadialEquiv_inverse_joint
