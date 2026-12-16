module

public import RicciVerification.GrushinLTransferBlendedLower
public import RicciVerification.GrushinLTransferScalarBounds

/-! True joint scalar bounds for the ACTUAL blended lower transfer. The
canonical bend, custom scalar and changing cutoff all vary. No unproved
joint bound or inverse regularity is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem lTransferCanonicalLowerHeight_difference {y v z w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hw : w∈Icc (0 : ℝ) (7/2)) :
    |((2/7)*z*(7/2-y))-((2/7)*w*(7/2-v))|≤2*|z-w|+|y-v| := by
  have hy0 : 0≤7/2-y := by linarith only [hy.2]
  have hy1 : 7/2-y≤(13/2 : ℝ) := by linarith only [hy.1]
  have he : ((2/7)*z*(7/2-y))-((2/7)*w*(7/2-v))=
      (2/7)*(z-w)*(7/2-y)+(2/7)*w*(v-y) := by ring
  have h1 : |(2/7)*(z-w)*(7/2-y)|≤(13/7 : ℝ)*|z-w| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2/7),abs_of_nonneg hy0]
    have h := mul_le_mul_of_nonneg_left hy1 (mul_nonneg (by norm_num : (0 : ℝ)≤2/7) (abs_nonneg (z-w)))
    linarith only [h]
  have h2 : |(2/7)*w*(v-y)|≤|y-v| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2/7),abs_of_nonneg hw.1,abs_sub_comm v y]
    have h := mul_le_mul_of_nonneg_right hw.2 (abs_nonneg (y-v))
    linarith only [h]
  rw [he]
  have h := abs_add_le ((2/7)*(z-w)*(7/2-y)) ((2/7)*w*(v-y))
  linarith only [h,h1,h2,abs_nonneg (z-w)]

 theorem lTransferBlendedLowerHeight_difference {x y z u v w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hv : v∈Icc (-3 : ℝ) 3)
    (hz : z∈Icc (0 : ℝ) (7/2)) (hw : w∈Icc (0 : ℝ) (7/2)) :
    |lTransferBlendedLowerHeight x y z-lTransferBlendedLowerHeight u v w|≤
      256*(|x-u|+|y-v|+|z-w|) := by
  let a := lTransferBlendWeight x y
  let b := lTransferBlendWeight u v
  let c : ℝ := (2/7)*z*(7/2-y)
  let d : ℝ := (2/7)*w*(7/2-v)
  let f := lTransferLowerHeight y z
  let g := lTransferLowerHeight v w
  have ha := lTransferBlendWeight_bounds x y
  have hab := lTransferBlendWeight_difference x y u v
  have hc : |c-d|≤2*|z-w|+|y-v| := lTransferCanonicalLowerHeight_difference hy hw
  have hf : |f-g|≤7*|z-w|+128*|y-v| := lTransferLowerHeight_difference hy hv hz hw
  have hg := lTransferLowerHeight_mem hv hw
  have hv0 : 0≤7/2-v := by linarith only [hv.2]
  have hv1 : 7/2-v≤(13/2 : ℝ) := by linarith only [hv.1]
  have hd0 : 0≤d := mul_nonneg (mul_nonneg (by norm_num) hw.1) hv0
  have hd1 : d≤(13/2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hw.2] : (2/7 : ℝ)*w≤1) hv0
    change (2/7 : ℝ)*w*(7/2-v)≤(13/2 : ℝ)
    linarith only [h,hv1]
  have hgd : |g-d|≤(13/2 : ℝ) := abs_le.mpr ⟨by linarith only [hg.1,hd1],by linarith only [hg.2,hv1,hd0]⟩
  have h1 : |(1-a)*(c-d)|≤|c-d| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2)]
    have h := mul_le_mul_of_nonneg_right (by change 1-lTransferBlendWeight x y≤1;linarith only [ha.1]) (abs_nonneg (c-d))
    simpa only [one_mul] using h
  have h2 : |a*(f-g)|≤|f-g| := by
    rw [abs_mul,abs_of_nonneg ha.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (f-g))
  have h3 : |(a-b)*(g-d)|≤20*(|x-u|+|y-v|) := by
    rw [abs_mul]
    have h := (mul_le_mul_of_nonneg_left hgd (abs_nonneg (a-b))).trans
      (mul_le_mul_of_nonneg_right hab (by norm_num : (0 : ℝ)≤13/2))
    linarith only [h,abs_nonneg (x-u),abs_nonneg (y-v)]
  have he : lTransferBlendedLowerHeight x y z-lTransferBlendedLowerHeight u v w=
      (1-a)*(c-d)+a*(f-g)+(a-b)*(g-d) := by
    unfold lTransferBlendedLowerHeight
    dsimp only [a,b,c,d,f,g]
    ring
  rw [he]
  have ht := (abs_add_le ((1-a)*(c-d)+a*(f-g)) ((a-b)*(g-d))).trans
    (add_le_add (abs_add_le ((1-a)*(c-d)) (a*(f-g))) (le_refl _))
  linarith only [ht,h1,h2,h3,hc,hf,abs_nonneg (x-u),abs_nonneg (y-v),abs_nonneg (z-w)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferCanonicalLowerHeight_difference
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_difference
