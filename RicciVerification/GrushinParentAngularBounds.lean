module

public import RicciVerification.GrushinParentAngularHomeomorph
public import RicciVerification.GrushinPositiveSquareRay
public import RicciVerification.GrushinKernelRadialFamilyBounds
public import RicciVerification.GrushinHomeomorphFamilyInverseBounds

/-! True uniform joint bounds in BOTH directions for the ACTUAL parent
angular homeomorphisms about the moving axis. All parent kernel/outer and
matching suppliers are proved. The inverse lower factor176 comes from
actual radial reconstruction, source square normalization and translation.
Product continuity uses its displayed max metric; circle metrics are true
ambient Euclidean chord metrics. No inner-shell assertion is supplied. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iParentBoundaryPoint_norm_lower (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (1/2 : ℝ)≤‖(3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z‖ := by
  exact kernelFrontier_norm_lower (ρ:=(1/2 : NNReal)) (by norm_num)
    (iCenteredParentSection_common_kernel z).1 (iCenteredParentSection_common_kernel z).2
    (iCenteredParentSection_isClosed z) (iParentBoundaryPoint_frontier z x)

 theorem iParentBoundaryPoint_joint (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist ((3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z)
      ((3 : ℝ) • unitSquareDirection y-originalHorizontalPoint zeroLabelParameter w)≤
      24*dist x y+280000000*dist z w := by
  have hdir := unitSquareDirection_dist_bound x y
  have haxis := originalHorizontalPoint_height_bound zeroLabelParameter z w
  rw [dist_eq_norm] at hdir haxis
  have hm := mul_le_mul_of_nonneg_left hdir (by norm_num : (0 : ℝ)≤3)
  rw [dist_eq_norm]
  rw [show ((3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z)-
      ((3 : ℝ) • unitSquareDirection y-originalHorizontalPoint zeroLabelParameter w)=
      (3 : ℝ) • (unitSquareDirection x-unitSquareDirection y)-
        (originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w) by rw [smul_sub];abel]
  have ht := norm_sub_le ((3 : ℝ) • (unitSquareDirection x-unitSquareDirection y))
    (originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<3)] at ht
  linarith only [hm,haxis,ht]

 theorem iParentAngularHomeomorph_joint (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iParentAngularHomeomorph z x) (iParentAngularHomeomorph w y)≤
      96*dist x y+1120000000*dist z w := by
  have h := normalize_dist_bound (ρ:=1/2) (by norm_num)
    ((3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z)
    ((3 : ℝ) • unitSquareDirection y-originalHorizontalPoint zeroLabelParameter w)
    (iParentBoundaryPoint_norm_lower z x) (iParentBoundaryPoint_norm_lower w y)
  rw [show (2 : ℝ)/(1/2)=4 by norm_num] at h
  have hh := mul_le_mul_of_nonneg_left (iParentBoundaryPoint_joint z w x y) (by norm_num : (0 : ℝ)≤4)
  change dist (iParentAngularHomeomorph z x : CrossSpace) (iParentAngularHomeomorph w y : CrossSpace)≤_
  rw [iParentAngularHomeomorph_apply,iParentAngularHomeomorph_apply,
    ←normalize_reciprocal_formula,←normalize_reciprocal_formula]
  exact h.trans (hh.trans_eq (by ring))

 theorem iParentAngularHomeomorph_joint_lipschitz : LipschitzWith 1120000097
    (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iParentAngularHomeomorph p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := iParentAngularHomeomorph_joint p.1 q.1 p.2 q.2
  have hz : dist p.1 q.1≤dist p q := by change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_left _ _
  have hx : dist p.2 q.2≤dist p q := by change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_right _ _
  have h0 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ)≤1120000000)
  have h1 := mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ)≤96)
  change dist (iParentAngularHomeomorph p.1 p.2) (iParentAngularHomeomorph q.1 q.2)≤(1120000097 : ℝ)*dist p q
  linarith only [h,h0,h1,dist_nonneg (x:=p) (y:=q)]

 theorem iParentRadialSphereHomeomorph_dist_bound (z : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iParentRadialSphereHomeomorph z x) (iParentRadialSphereHomeomorph z y)≤264*dist x y := by
  have h := kernelRadialSphere_family_joint iCenteredParentSection (ρ:=1/2) (R:=11) (K:=280000000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun q => (iCenteredParentSection_common_kernel q).1)
    (fun q => (iCenteredParentSection_common_kernel q).2)
    (fun q p hp => by simpa only [mem_closedBall,dist_zero_right] using iCenteredParentSection_outer q hp)
    (fun q p u hu => iCenteredParentSection_matching q p hu) z z x y
  norm_num at h
  change ‖(iParentRadialSphereHomeomorph z x : CrossSpace)-(iParentRadialSphereHomeomorph z y : CrossSpace)‖≤_
  rw [iParentRadialSphereHomeomorph_apply,iParentRadialSphereHomeomorph_apply]
  simpa only [one_div] using h

 theorem iParentAngularHomeomorph_radial_recover (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (iParentRadialSphereHomeomorph z (iParentAngularHomeomorph z x) : CrossSpace)=
      (3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z := by
  unfold iParentAngularHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  change (squareRadialSphereHomeomorph (r:=3) (by norm_num) x : CrossSpace)-
    originalHorizontalPoint zeroLabelParameter z=_
  rw [squareRadialSphereHomeomorph_apply]
  change ((3 : ℝ)/crossGauge (x : CrossSpace)) • (x : CrossSpace)-originalHorizontalPoint zeroLabelParameter z=_
  apply congrArg (fun v : CrossSpace => v-originalHorizontalPoint zeroLabelParameter z)
  rw [unitSquareDirection,smul_smul]
  congr 1
  ring

 theorem iParentAngularHomeomorph_lower (z : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist x y≤176*dist (iParentAngularHomeomorph z x) (iParentAngularHomeomorph z y) := by
  have hs := normalize_dist_bound (ρ:=3) (by norm_num)
    ((3 : ℝ) • unitSquareDirection x) ((3 : ℝ) • unitSquareDirection y)
    (positiveSquareRay_norm_lower (by norm_num) x) (positiveSquareRay_norm_lower (by norm_num) y)
  rw [positiveSquareRay_normalize (by norm_num),positiveSquareRay_normalize (by norm_num)] at hs
  have hr := iParentRadialSphereHomeomorph_dist_bound z (iParentAngularHomeomorph z x) (iParentAngularHomeomorph z y)
  change dist (iParentRadialSphereHomeomorph z (iParentAngularHomeomorph z x) : CrossSpace)
    (iParentRadialSphereHomeomorph z (iParentAngularHomeomorph z y) : CrossSpace)≤_ at hr
  rw [iParentAngularHomeomorph_radial_recover,iParentAngularHomeomorph_radial_recover] at hr
  have he : dist ((3 : ℝ) • unitSquareDirection x) ((3 : ℝ) • unitSquareDirection y)=
      dist ((3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z)
        ((3 : ℝ) • unitSquareDirection y-originalHorizontalPoint zeroLabelParameter z) := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  calc
    _ ≤ (2/3 : ℝ)*dist ((3 : ℝ) • unitSquareDirection x) ((3 : ℝ) • unitSquareDirection y) := hs
    _ = _ := congrArg (fun t : ℝ => (2/3)*t) he
    _ ≤ (2/3 : ℝ)*(264*dist (iParentAngularHomeomorph z x) (iParentAngularHomeomorph z y)) :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = _ := by ring

 theorem iParentAngularHomeomorph_inverse_joint (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist ((iParentAngularHomeomorph z).symm x) ((iParentAngularHomeomorph w).symm y)≤
      176*dist x y+197120000000*dist z w := by
  have hh (q p : HorizontalLevel) (u : sphere (0 : CrossSpace) 1) :
      dist (iParentAngularHomeomorph q u) (iParentAngularHomeomorph p u)≤1120000000*dist q p := by
    simpa only [dist_self,mul_zero,zero_add] using iParentAngularHomeomorph_joint q p u u
  have h := homeomorphFamily_inverse_joint iParentAngularHomeomorph (L:=176) (D:=1120000000)
    (by norm_num) iParentAngularHomeomorph_lower hh z w x y
  norm_num at h
  exact h

 theorem iParentAngularHomeomorph_inverse_joint_lipschitz : LipschitzWith (176+176*1120000097)
    (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => (iParentAngularHomeomorph p.1).symm p.2) :=
    homeomorphFamily_inverse_joint_lipschitz iParentAngularHomeomorph (L:=176) (C:=1120000097)
      iParentAngularHomeomorph_lower iParentAngularHomeomorph_joint_lipschitz

 theorem iParentAngularHomeomorph_inverse_joint_continuous :
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => (iParentAngularHomeomorph p.1).symm p.2) :=
    iParentAngularHomeomorph_inverse_joint_lipschitz.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iParentBoundaryPoint_norm_lower
#print axioms RicciVerification.Grushin.Wu.iParentBoundaryPoint_joint
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_joint
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iParentRadialSphereHomeomorph_dist_bound
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_radial_recover
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_lower
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_inverse_joint
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_inverse_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_inverse_joint_continuous
