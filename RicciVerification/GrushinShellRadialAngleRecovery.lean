module

public import RicciVerification.GrushinShellRadialBounds
public import RicciVerification.GrushinShellRadialEquiv

/-! Quantitative recovery of the actual parent angle and gauge from radial
shell points at possibly DIFFERENT heights. The positive norm margin is
paid by actual shell membership at both endpoints. No fixed-height-only
estimate is substituted for joint inverse control. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint iParentAngularHomeomorph

 theorem iShellCenteredRadialPoint_normalize (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    NormedSpace.normalize (iShellCenteredRadialPoint s z θ)=
      (iParentAngularHomeomorph z θ : CrossSpace) := by
  have hpos : 0< iShellRayCoefficient s z θ :=
    (iShellInnerRayFraction_bounds z θ).1.trans_le (iShellRayCoefficient_bounds s z θ).1
  rw [iShellCenteredRadialPoint,NormedSpace.normalize_smul_of_pos hpos,
    normalize_reciprocal_formula,iParentAngularHomeomorph_apply]
  rfl

 theorem iCenteredParentSection_gauge_joint_bounded (z w : HorizontalLevel) (u v : CrossSpace)
    (hv : v∈iCenteredParentSection w) :
    |gauge (iCenteredParentSection z) u-gauge (iCenteredParentSection w) v|≤
      2*dist u v+12320000000*dist z w := by
  have h := kernelGauge_family_point_difference iCenteredParentSection
    (ρ:=(1/2 : ℝ)) (K:=280000000) (by norm_num) (by norm_num)
    (fun q => (iCenteredParentSection_common_kernel q).1)
    (fun q => (iCenteredParentSection_common_kernel q).2)
    iCenteredParentSection_matching z w u v
  have hn := div_le_div_of_nonneg_right (iCenteredParentSection_outer w hv)
    (by norm_num : (0 : ℝ)≤1/2)
  have hm := mul_le_mul_of_nonneg_left hn
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤280000000)
      (dist_nonneg (x:=z) (y:=w))) (by norm_num : (0 : ℝ)≤1/2))
  have hb := h.trans (add_le_add (le_refl (‖u-v‖/(1/2 : ℝ))) hm)
  rw [←dist_eq_norm u v] at hb
  norm_num at hb
  linarith only [hb]

 theorem iShellRayCoefficient_recovery_joint (s t : AngularContractionTime) (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    |iShellRayCoefficient s z θ-iShellRayCoefficient t w ψ|≤
      (10 : ℝ) ^ 11*(dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+dist z w) := by
  rw [←iShellCenteredRadialPoint_parent_gauge s z θ,←iShellCenteredRadialPoint_parent_gauge t w ψ]
  have h := iCenteredParentSection_gauge_joint_bounded z w
    (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)
    (iShellCenteredRadialPoint_mem t w ψ).1
  have h1 : 0≤dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ) := dist_nonneg
  have h2 : 0≤dist z w := dist_nonneg
  norm_num
  linarith only [h,h1,h2]

 theorem iShellRadialAngle_recovery_joint (s t : AngularContractionTime) (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    dist θ ψ≤(10 : ℝ) ^ 18*
      (dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+dist z w) := by
  let ρ : ℝ := 7*iShellTaperWidth/9900
  have hW := iShellTaperChoice.1
  have hρ : 0<ρ := by dsimp [ρ];positivity
  have hn := normalize_dist_bound hρ (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)
    (iShellCenteredSlice_norm_lower z (iShellCenteredRadialPoint_mem s z θ))
    (iShellCenteredSlice_norm_lower w (iShellCenteredRadialPoint_mem t w ψ))
  rw [iShellCenteredRadialPoint_normalize,iShellCenteredRadialPoint_normalize] at hn
  change dist (iParentAngularHomeomorph z θ) (iParentAngularHomeomorph w ψ)≤
    (2/ρ)*dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ) at hn
  have hg := iParentAngularHomeomorph_inverse_joint z w (iParentAngularHomeomorph z θ) (iParentAngularHomeomorph w ψ)
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hg
  have hC : 352/ρ≤(10 : ℝ) ^ 18 := by norm_num [ρ,iShellTaperWidth]
  calc
    _ ≤ 176*((2/ρ)*dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ))+
        197120000000*dist z w :=
      hg.trans (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num)) (le_refl _))
    _ = (352/ρ)*dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+
        197120000000*dist z w := by ring
    _ ≤ ((10 : ℝ) ^ 18)*dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t w ψ)+
        ((10 : ℝ) ^ 18)*dist z w := add_le_add
      (mul_le_mul_of_nonneg_right hC dist_nonneg)
      (mul_le_mul_of_nonneg_right (by norm_num : (197120000000 : ℝ)≤(10 : ℝ) ^ 18) dist_nonneg)
    _ = _ := by ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_normalize
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_gauge_joint_bounded
#print axioms RicciVerification.Grushin.Wu.iShellRayCoefficient_recovery_joint
#print axioms RicciVerification.Grushin.Wu.iShellRadialAngle_recovery_joint
