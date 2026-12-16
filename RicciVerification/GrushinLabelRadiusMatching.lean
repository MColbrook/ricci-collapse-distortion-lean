module

public import RicciVerification.GrushinHorizontalSectionFamily

/-! Actual point matching when the ORIGINAL source label square changes
width. A real cylinder preimage at the new width is constructed by scaling
both labels and retaining source time. True Euclidean distance is bounded
by the coordinate absolute sum. The centered physical families retain
both the width error and height error, with no assumed point matching. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem rescaled_label_bound {r s x : ℝ} (hr : 0<r) (hs : 0≤s) (hx : |x|≤r) :
    |(s/r)*x|≤s := by
  have hratio : 0≤s/r := div_nonneg hs hr.le
  rw [abs_mul,abs_of_nonneg hratio]
  calc
    _ ≤ (s/r)*r := mul_le_mul_of_nonneg_left hx hratio
    _ = s := div_mul_cancel₀ _ hr.ne'

 theorem rescaled_label_difference {r s x : ℝ} (hr : 0<r) (hx : |x|≤r) :
    |x-(s/r)*x|≤|r-s| := by
  rw [show x-(s/r)*x=(1-s/r)*x by ring,abs_mul]
  calc
    _ ≤ |1-s/r| * r := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = |(1-s/r)*r| := by rw [abs_mul,abs_of_pos hr]
    _ = |r-s| := by congr 1;field_simp [hr.ne'] <;> ring

 theorem parameterLabelRadius_matching {r s : ℝ} (hr : 0<r) (hs0 : 0≤s) (hs : s≤3/7)
    (q : parameterCylinder) (hq : q∈horizontalLabelDomain r) :
    ∃q'∈horizontalLabelDomain s,dist q q'≤2*|r-s| := by
  let v := stripPoint ((s/r)*(q : UnitSpace) 0) ((s/r)*(q : UnitSpace) 1) ((q : UnitSpace) 2)
  have ha := rescaled_label_bound hr hs0 hq.1
  have hb := rescaled_label_bound hr hs0 hq.2
  have hv : v∈parameterCylinder := by
    change (s/r)*(q : UnitSpace) 0∈Icc (-3/7 : ℝ) (3/7) ∧
      (s/r)*(q : UnitSpace) 1∈Icc (-3/7 : ℝ) (3/7) ∧ (q : UnitSpace) 2∈Icc (0 : ℝ) 49
    refine ⟨?_,?_,q.property.2.2⟩
    · exact ⟨by linarith only [(abs_le.mp ha).1,hs],(abs_le.mp ha).2.trans hs⟩
    · exact ⟨by linarith only [(abs_le.mp hb).1,hs],(abs_le.mp hb).2.trans hs⟩
  refine ⟨⟨v,hv⟩,⟨ha,hb⟩,?_⟩
  have hd := dist_le_coordinate_abs_sum (q : UnitSpace) v
  have h0 := rescaled_label_difference (s:=s) hr hq.1
  have h1 := rescaled_label_difference (s:=s) hr hq.2
  change dist (q : UnitSpace) v≤2*|r-s|
  change dist (q : UnitSpace) v≤|(q : UnitSpace) 0-(s/r)*(q : UnitSpace) 0|+
    |(q : UnitSpace) 1-(s/r)*(q : UnitSpace) 1|+|(q : UnitSpace) 2-(q : UnitSpace) 2| at hd
  rw [sub_self,abs_zero,add_zero] at hd
  linarith only [hd,h0,h1]

 theorem centeredOriginalHorizontalSection_width_height_matching {r s : ℝ}
    (hr : 0<r) (hs0 : 0≤s) (hs : s≤3/7) (z w : HorizontalLevel)
    {u : CrossSpace} (hu : u∈centeredOriginalHorizontalSection r z) :
    ∃v∈centeredOriginalHorizontalSection s w,‖u-v‖≤80000000*|r-s|+560000000*dist z w := by
  obtain ⟨q,hq,rfl⟩ := hu
  obtain ⟨q',hq',hd⟩ := parameterLabelRadius_matching hr hs0 hs q hq
  refine ⟨originalHorizontalPoint q' w-originalHorizontalPoint zeroLabelParameter w,⟨q',hq',rfl⟩,?_⟩
  have hf := (originalHorizontalPoint_label_lipschitz z).dist_le_mul q q'
  change dist (originalHorizontalPoint q z) (originalHorizontalPoint q' z)≤(40000000 : ℝ)*dist q q' at hf
  have hxy : ‖originalHorizontalPoint q z-originalHorizontalPoint q' z‖≤80000000*|r-s| := by
    change dist (originalHorizontalPoint q z) (originalHorizontalPoint q' z)≤80000000*|r-s|
    exact hf.trans (by nlinarith only [hd])
  have hzw := originalHorizontalPoint_height_bound q' z w
  have haxis := originalHorizontalPoint_height_bound zeroLabelParameter z w
  change ‖originalHorizontalPoint q' z-originalHorizontalPoint q' w‖≤(280000000 : ℝ)*dist z w at hzw
  change ‖originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w‖≤
    (280000000 : ℝ)*dist z w at haxis
  rw [show (originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z)-
      (originalHorizontalPoint q' w-originalHorizontalPoint zeroLabelParameter w)=
      ((originalHorizontalPoint q z-originalHorizontalPoint q' z)+
        (originalHorizontalPoint q' z-originalHorizontalPoint q' w))-
      (originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w) by abel]
  calc
    _ ≤ ‖(originalHorizontalPoint q z-originalHorizontalPoint q' z)+
        (originalHorizontalPoint q' z-originalHorizontalPoint q' w)‖+
      ‖originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w‖ := norm_sub_le _ _
    _ ≤ (‖originalHorizontalPoint q z-originalHorizontalPoint q' z‖+
        ‖originalHorizontalPoint q' z-originalHorizontalPoint q' w‖)+
      ‖originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w‖ :=
      add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ _ := by linarith only [hxy,hzw,haxis]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.rescaled_label_bound
#print axioms RicciVerification.Grushin.Wu.rescaled_label_difference
#print axioms RicciVerification.Grushin.Wu.parameterLabelRadius_matching
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_width_height_matching
