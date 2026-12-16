module

public import RicciVerification.GrushinShellRayData

/-! Quantitative inner ray fractions for the ACTUAL fixed tapered body.
All numerical slack below is rational arithmetic checked by `norm_num`.
The large uniform constants are independent of height and direction. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 theorem reciprocal_abs_bound_above_one {a b : ℝ} (ha : 1≤a) (hb : 1≤b) :
    |1/a-1/b|≤|a-b| := by
  have ha0 : 0<a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0<b := lt_of_lt_of_le zero_lt_one hb
  have hab0 : 0<a*b := mul_pos ha0 hb0
  have hab : 1≤a*b := by
    calc
      (1 : ℝ)=1*1 := by norm_num
      _ ≤ a*b := mul_le_mul ha hb (by norm_num) ha0.le
  have he : 1/a-1/b=(b-a)/(a*b) := by field_simp [ha0.ne',hb0.ne']
  rw [he,abs_div,abs_of_pos hab0,abs_sub_comm b a]
  apply (div_le_iff₀ hab0).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hab (abs_nonneg (a-b))

 theorem iShellParentRayPoint_inner_gauge_lower (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    2≤gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ) := by
  have h := iShellTaper_parent_ray_gap z (iShellParentRayPoint_frontier z θ)
  have hm := (div_le_iff₀ h.1).mp h.2
  linarith only [hm]

 theorem iShellParentRayPoint_inner_gauge_joint (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    |gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ)-
      gauge (iTaperedCenteredSection iShellTaperWidth w) (iShellParentRayPoint w ψ)|≤
      (10 : ℝ) ^ 41*(dist θ ψ+dist z w) := by
  let ρ : ℝ := 7*iShellTaperWidth/9900
  have hW := iShellTaperChoice.1
  have hρ : 0<ρ := by dsimp [ρ];positivity
  have hg := iTaperedCenteredSection_gauge_joint hW iShellTaperChoice.2.1 z w
    (iShellParentRayPoint z θ) (iShellParentRayPoint w ψ)
  have hp := iParentBoundaryPoint_joint z w θ ψ
  change dist (iShellParentRayPoint z θ) (iShellParentRayPoint w ψ)≤
    24*dist θ ψ+280000000*dist z w at hp
  rw [dist_eq_norm] at hp
  have h1 := div_le_div_of_nonneg_right hp hρ.le
  have h2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (iShellParentRayPoint_norm_upper w ψ) hρ.le)
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤800000000) (dist_nonneg (x:=z) (y:=w))) hρ.le)
  have hθ : 24/ρ≤(10 : ℝ) ^ 41 := by norm_num [ρ,iShellTaperWidth]
  have hz : 280000000/ρ+(800000000*11)/(ρ*ρ)≤(10 : ℝ) ^ 41 := by
    norm_num [ρ,iShellTaperWidth]
  calc
    _ ≤ (24*dist θ ψ+280000000*dist z w)/ρ+((800000000*dist z w)/ρ)*(11/ρ) :=
      hg.trans (add_le_add h1 h2)
    _ = (24/ρ)*dist θ ψ+(280000000/ρ+(800000000*11)/(ρ*ρ))*dist z w := by ring
    _ ≤ ((10 : ℝ) ^ 41)*dist θ ψ+((10 : ℝ) ^ 41)*dist z w :=
      add_le_add (mul_le_mul_of_nonneg_right hθ dist_nonneg) (mul_le_mul_of_nonneg_right hz dist_nonneg)
    _ = _ := by ring

 theorem iShellInnerRayFraction_joint (z w : HorizontalLevel)
    (θ ψ : sphere (0 : CrossSpace) 1) :
    |iShellInnerRayFraction z θ-iShellInnerRayFraction w ψ|≤
      (10 : ℝ) ^ 41*(dist θ ψ+dist z w) := by
  have hz := iShellParentRayPoint_inner_gauge_lower z θ
  have hw := iShellParentRayPoint_inner_gauge_lower w ψ
  have h := reciprocal_abs_bound_above_one
    (a:=gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ))
    (b:=gauge (iTaperedCenteredSection iShellTaperWidth w) (iShellParentRayPoint w ψ))
    (by linarith only [hz]) (by linarith only [hw])
  exact h.trans (iShellParentRayPoint_inner_gauge_joint z w θ ψ)

 theorem iShellInnerRayFraction_joint_lipschitz :
    LipschitzWith (10 ^ 42 : NNReal) (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      iShellInnerRayFraction p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := iShellInnerRayFraction_joint p.1 q.1 p.2 q.2
  have hz : dist p.1 q.1≤dist p q := by
    change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have hθ : dist p.2 q.2≤dist p q := by
    change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left (add_le_add hθ hz) (by positivity : 0≤(10 : ℝ) ^ 41)
  change |iShellInnerRayFraction p.1 p.2-iShellInnerRayFraction q.1 q.2|≤((10 : ℝ) ^ 42)*dist p q
  have hd : 0≤dist p q := dist_nonneg
  norm_num at h hm ⊢
  linarith only [h,hm,hd]

 theorem iShellInnerRayFraction_joint_continuous :
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iShellInnerRayFraction p.1 p.2) :=
    iShellInnerRayFraction_joint_lipschitz.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.reciprocal_abs_bound_above_one
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_inner_gauge_lower
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_inner_gauge_joint
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_joint
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_joint_continuous
