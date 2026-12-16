module

public import RicciVerification.GrushinInterpolatedHeight

/-! True joint metric control for the original-source shell height
interpolation. The three parameter coordinates carry the canonical maximum
product metric; physical height retains its inherited real distance. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iSourceBoundaryHeight

 theorem unitLinearInterpolation_abs_bound (s t z w a b : ℝ)
    (hs : s∈Icc (0 : ℝ) 1) (hw : w∈Icc (0 : ℝ) 7) (hb : b∈Icc (0 : ℝ) 7) :
    |(s*z+(1-s)*a)-(t*w+(1-t)*b)|≤|z-w|+|a-b|+7*|s-t| := by
  have hsa : |s|≤1 := by rw [abs_of_nonneg hs.1];exact hs.2
  have hsc : |1-s|≤1 := by rw [abs_of_nonneg (by linarith only [hs.2])];linarith only [hs.1]
  have hwb : |w-b|≤7 := abs_le.mpr ⟨by linarith only [hw.1,hb.2],by linarith only [hw.2,hb.1]⟩
  have h0 := mul_le_mul_of_nonneg_right hsa (abs_nonneg (z-w))
  have h1 := mul_le_mul_of_nonneg_right hsc (abs_nonneg (a-b))
  have h2 := mul_le_mul_of_nonneg_left hwb (abs_nonneg (s-t))
  rw [show (s*z+(1-s)*a)-(t*w+(1-t)*b)=s*(z-w)+(1-s)*(a-b)+(s-t)*(w-b) by ring]
  have ht := abs_add_le (s*(z-w)) ((1-s)*(a-b))
  have hf := abs_add_le (s*(z-w)+(1-s)*(a-b)) ((s-t)*(w-b))
  rw [abs_mul,abs_mul] at ht
  rw [abs_mul] at hf
  nlinarith only [ht,hf,h0,h1,h2]

 theorem iShellInterpolatedHeight_joint {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s t : AngularContractionTime) (z w : HorizontalLevel) (θ ψ : sphere (0 : CrossSpace) 1) :
    |iShellInterpolatedHeight hη0 hη s z θ-iShellInterpolatedHeight hη0 hη t w ψ|≤
      8256*dist θ ψ+26833*dist z w+7*dist s t := by
  have h := unitLinearInterpolation_abs_bound (s : ℝ) (t : ℝ) (z : ℝ) (w : ℝ)
    (iSourceBoundaryHeight hη0 hη z θ) (iSourceBoundaryHeight hη0 hη w ψ)
    s.property w.property (iSourceBoundaryHeight_bounds hη0 hη w ψ)
  change |iShellInterpolatedHeight hη0 hη s z θ-iShellInterpolatedHeight hη0 hη t w ψ|≤
    dist z w+|iSourceBoundaryHeight hη0 hη z θ-iSourceBoundaryHeight hη0 hη w ψ|+7*dist s t at h
  have hh := iSourceBoundaryHeight_joint hη0 hη z w θ ψ
  linarith only [h,hh]

 def iShellInterpolatedLevel {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) : HorizontalLevel :=
    ⟨iShellInterpolatedHeight hη0 hη s z θ,iShellInterpolatedHeight_bounds hη0 hη s z θ⟩

 theorem iShellInterpolatedLevel_inner {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedLevel hη0 hη ⟨0,by norm_num⟩ z θ=iSourceBoundaryLevel hη0 hη z θ := by
  apply Subtype.ext
  exact iShellInterpolatedHeight_inner hη0 hη z θ

 theorem iShellInterpolatedLevel_outer {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedLevel hη0 hη ⟨1,by norm_num⟩ z θ=z := by
  apply Subtype.ext
  exact iShellInterpolatedHeight_outer hη0 hη z θ

 theorem iShellInterpolatedLevel_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (s : AngularContractionTime) (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInterpolatedLevel hη0 hη s (horizontalLevelReflection z) θ=
      horizontalLevelReflection (iShellInterpolatedLevel hη0 hη s z θ) := by
  apply Subtype.ext
  exact iShellInterpolatedHeight_reflection hη0 hη s z θ

 theorem iShellInterpolatedHeight_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 50000 (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel =>
      iShellInterpolatedHeight hη0 hη p.1.1 p.2 p.1.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := iShellInterpolatedHeight_joint hη0 hη p.1.1 q.1.1 p.2 q.2 p.1.2 q.1.2
  have hfirst : dist p.1 q.1≤dist p q := by change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_left _ _
  have hs : dist p.1.1 q.1.1≤dist p.1 q.1 := by change dist p.1.1 q.1.1≤max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2);exact le_max_left _ _
  have hθ : dist p.1.2 q.1.2≤dist p.1 q.1 := by change dist p.1.2 q.1.2≤max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2);exact le_max_right _ _
  have hz : dist p.2 q.2≤dist p q := by change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_right _ _
  have hs' := hs.trans hfirst
  have hθ' := hθ.trans hfirst
  change |iShellInterpolatedHeight hη0 hη p.1.1 p.2 p.1.2-iShellInterpolatedHeight hη0 hη q.1.1 q.2 q.1.2|≤(50000 : ℝ)*dist p q
  linarith only [h,hs',hθ',hz,dist_nonneg (x:=p) (y:=q)]

 theorem iShellInterpolatedLevel_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 50000 (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel =>
      iShellInterpolatedLevel hη0 hη p.1.1 p.2 p.1.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change |iShellInterpolatedHeight hη0 hη p.1.1 p.2 p.1.2-iShellInterpolatedHeight hη0 hη q.1.1 q.2 q.1.2|≤(50000 : ℝ)*dist p q
  exact (iShellInterpolatedHeight_joint_lipschitz hη0 hη).dist_le_mul p q

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unitLinearInterpolation_abs_bound
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_joint
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_inner
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_outer
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_reflection
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedHeight_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_joint_lipschitz
