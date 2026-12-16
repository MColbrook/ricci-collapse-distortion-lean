module

public import RicciVerification.GrushinOriginalAngularBounds
public import RicciVerification.GrushinPositiveSquareRay
public import RicciVerification.GrushinKernelRadialFamilyBounds
public import RicciVerification.GrushinHomeomorphFamilyInverseBounds

/-! True uniform inverse estimates for the ACTUAL original marked angular
family. Source labels are recovered from actual radial frontier points via
the ORIGINAL horizontal chart. Positive source width pays normalization;
no inverse angular bound is assumed. The generic genuine-family inverse
estimate then pays joint parameter dependence and continuity. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iTaperedBoundaryLabel iTaperedSquareSphereHomeomorph originalHorizontalPoint iOriginalAngularHomeomorph iTaperedSectionSphereHomeomorph

 def iAngularOuterBound (η : ℝ) : ℝ := 1+80000000*η
 def iAngularRadialFactor (η : ℝ) : ℝ :=
    2*iAngularOuterBound η+(iAngularOuterBound η ^ 2)/(7*η/9900)
 def iAngularInverseFactor (η : ℝ) : ℝ :=
    (2/η)*(14449*1272*12773)*iAngularRadialFactor η

 theorem iTaperedSectionSphereHomeomorph_dist_bound {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iTaperedSectionSphereHomeomorph hη0 hη z x) (iTaperedSectionSphereHomeomorph hη0 hη z y)≤
      iAngularRadialFactor η*dist x y := by
  have hw : η≤3/7 := iSmallTaperWidth_le_original hη
  have hρ : 0<7*η/9900 := by positivity
  have hR : 0< iAngularOuterBound η := by unfold iAngularOuterBound;positivity
  have houter (q : HorizontalLevel) : iTaperedCenteredSection η q⊆closedBall (0 : CrossSpace) (iAngularOuterBound η) := by
    intro p hp
    have h := iTaperedCenteredSection_outer hη0.le hw q hp
    have hb : max (80000000*η) (6/7 : ℝ)≤ iAngularOuterBound η := by
      unfold iAngularOuterBound
      exact max_le (by linarith) (by linarith only [hη0])
    simpa only [mem_closedBall,dist_zero_right] using h.trans hb
  have h := kernelRadialSphere_family_joint (iTaperedCenteredSection η)
    (ρ:=7*η/9900) (R:=iAngularOuterBound η) (K:=800000000) hρ hR (by norm_num)
    (fun q => (iTaperedCenteredSection_common_kernel hη0.le hη q).1)
    (fun q => (iTaperedCenteredSection_common_kernel hη0.le hη q).2) houter
    (fun q p u hu => iTaperedCenteredSection_matching hη0 hw q p hu) z z x y
  simp only [dist_self,mul_zero,add_zero] at h
  change ‖(iTaperedSectionSphereHomeomorph hη0 hη z x : CrossSpace)-
    (iTaperedSectionSphereHomeomorph hη0 hη z y : CrossSpace)‖≤_
  rw [iTaperedSectionSphereHomeomorph_apply,iTaperedSectionSphereHomeomorph_apply]
  simpa only [one_div,iAngularRadialFactor] using h

 theorem iOriginalAngularHomeomorph_radial_recover {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (iTaperedSectionSphereHomeomorph hη0 hη z (iOriginalAngularHomeomorph hη0 hη z x) : CrossSpace)=
      iTaperedBoundaryPoint hη0 (iSmallTaperWidth_le_original hη) z x := by
  unfold iOriginalAngularHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  unfold closedSubsetFrontierHomeomorph iTaperedBoundaryPoint iTaperedBoundaryLabel
  rfl

 theorem iOriginalAngularHomeomorph_lower {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist x y≤ iAngularInverseFactor η*dist (iOriginalAngularHomeomorph hη0 hη z x) (iOriginalAngularHomeomorph hη0 hη z y) := by
  have hw : η≤3/7 := iSmallTaperWidth_le_original hη
  have hb := iTaperedPhysicalWidth_bounds hw z.property
  have hR : 0< iTaperedPhysicalWidth η z := hη0.trans_le hb.1
  have hx : η≤‖(iTaperedBoundaryLabel hη0 hw z x : CrossSpace)‖ := by
    rw [iTaperedBoundaryLabel_square_direction]
    exact hb.1.trans (positiveSquareRay_norm_lower hR.le x)
  have hy : η≤‖(iTaperedBoundaryLabel hη0 hw z y : CrossSpace)‖ := by
    rw [iTaperedBoundaryLabel_square_direction]
    exact hb.1.trans (positiveSquareRay_norm_lower hR.le y)
  have hs := normalize_dist_bound hη0 (iTaperedBoundaryLabel hη0 hw z x : CrossSpace)
    (iTaperedBoundaryLabel hη0 hw z y : CrossSpace) hx hy
  rw [iTaperedBoundaryLabel_square_direction,iTaperedBoundaryLabel_square_direction,
    positiveSquareRay_normalize hR,positiveSquareRay_normalize hR] at hs
  have hl := horizontalSquarePoint_lower hb.2 z (iTaperedBoundaryLabel hη0 hw z x) (iTaperedBoundaryLabel hη0 hw z y)
  change dist (iTaperedBoundaryLabel hη0 hw z x : CrossSpace) (iTaperedBoundaryLabel hη0 hw z y : CrossSpace)≤
    (14449*1272*12773)*dist (iTaperedBoundaryPoint hη0 hw z x) (iTaperedBoundaryPoint hη0 hw z y) at hl
  have hr := iTaperedSectionSphereHomeomorph_dist_bound hη0 hη z
    (iOriginalAngularHomeomorph hη0 hη z x) (iOriginalAngularHomeomorph hη0 hη z y)
  change dist (iTaperedSectionSphereHomeomorph hη0 hη z (iOriginalAngularHomeomorph hη0 hη z x) : CrossSpace)
    (iTaperedSectionSphereHomeomorph hη0 hη z (iOriginalAngularHomeomorph hη0 hη z y) : CrossSpace)≤_ at hr
  rw [iOriginalAngularHomeomorph_radial_recover,iOriginalAngularHomeomorph_radial_recover] at hr
  calc
    _ ≤ (2/η)*dist (iTaperedBoundaryLabel hη0 hw z x : CrossSpace) (iTaperedBoundaryLabel hη0 hw z y : CrossSpace) := by
      change dist (x : CrossSpace) (y : CrossSpace)≤_
      simpa only [iTaperedBoundaryLabel_square_direction] using hs
    _ ≤ (2/η)*((14449*1272*12773)*dist (iTaperedBoundaryPoint hη0 hw z x) (iTaperedBoundaryPoint hη0 hw z y)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (2/η)*((14449*1272*12773)*(iAngularRadialFactor η*
        dist (iOriginalAngularHomeomorph hη0 hη z x) (iOriginalAngularHomeomorph hη0 hη z y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by norm_num)) (by positivity)
    _ = _ := by unfold iAngularInverseFactor;ring

 theorem iOriginalAngularHomeomorph_uniform_lower {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃L : NNReal,1≤L ∧ ∀z x y,dist x y≤(L : ℝ)*
      dist (iOriginalAngularHomeomorph hη0 hη z x) (iOriginalAngularHomeomorph hη0 hη z y) := by
  have hnonneg : 0≤ iAngularInverseFactor η := by
    unfold iAngularInverseFactor iAngularRadialFactor iAngularOuterBound
    positivity
  let L : NNReal := ⟨1+iAngularInverseFactor η,by positivity⟩
  refine ⟨L,?_,?_⟩
  · change (1 : ℝ)≤1+iAngularInverseFactor η
    linarith only [hnonneg]
  · intro z x y
    exact (iOriginalAngularHomeomorph_lower hη0 hη z x y).trans
      (mul_le_mul_of_nonneg_right (by change iAngularInverseFactor η≤1+iAngularInverseFactor η;linarith) dist_nonneg)

 theorem iOriginalAngularHomeomorph_inverse_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃C : NNReal,1≤C ∧ LipschitzWith C
      (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => (iOriginalAngularHomeomorph hη0 hη p.1).symm p.2) := by
  obtain ⟨L,hL,hlower⟩ := iOriginalAngularHomeomorph_uniform_lower hη0 hη
  obtain ⟨C,hC,hjoint⟩ := iOriginalAngularHomeomorph_joint_lipschitz hη0 hη
  refine ⟨L+L*C,hL.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  exact homeomorphFamily_inverse_joint_lipschitz (iOriginalAngularHomeomorph hη0 hη) hlower hjoint

 theorem iOriginalAngularHomeomorph_inverse_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => (iOriginalAngularHomeomorph hη0 hη p.1).symm p.2) := by
  obtain ⟨C,hC,h⟩ := iOriginalAngularHomeomorph_inverse_joint_lipschitz hη0 hη
  exact h.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iTaperedSectionSphereHomeomorph_dist_bound
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_radial_recover
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_lower
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_uniform_lower
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_inverse_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_inverse_joint_continuous
