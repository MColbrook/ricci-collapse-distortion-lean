module

public import RicciVerification.GrushinLTransferLowerScalar

/-! Explicit joint quantitative control for the actual marked-transfer
scalar. The moving threshold and nonzero denominator are paid; no uniform
joint continuity or inverse estimate is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem lTransferSlope_difference {y v : ℝ} (hy : y∈Icc (-3 : ℝ) 3) (hv : v∈Icc (-3 : ℝ) 3) :
    |lTransferSlope y-lTransferSlope v|≤32* |y-v| := by
  have hdy := lTransferThreshold_denominator_bounds hy
  have hdv := lTransferThreshold_denominator_bounds hv
  have hypos : 0<7/2-lTransferThreshold y := by linarith only [hdy.1]
  have hvpos : 0<7/2-lTransferThreshold v := by linarith only [hdv.1]
  have hav := lTransferSlope_bounds hv
  have hav0 : 0≤lTransferSlope v := (by norm_num : (0 : ℝ)≤1/85).trans hav.1
  have hh := lTransferThreshold_difference y v
  have hn : |(7/2-y-lTransferThreshold y)-(7/2-v-lTransferThreshold v)|≤2* |y-v| := by
    rw [show (7/2-y-lTransferThreshold y)-(7/2-v-lTransferThreshold v)=
      -((y-v)+(lTransferThreshold y-lTransferThreshold v)) by ring,abs_neg]
    have h := abs_add_le (y-v) (lTransferThreshold y-lTransferThreshold v)
    linarith only [h,hh]
  have hd : |(7/2-lTransferThreshold v)-(7/2-lTransferThreshold y)|≤|y-v| := by
    rw [show (7/2-lTransferThreshold v)-(7/2-lTransferThreshold y)=lTransferThreshold y-lTransferThreshold v by ring]
    exact hh
  have hyc : lTransferSlope y*(7/2-lTransferThreshold y)=7/2-y-lTransferThreshold y := by
    rw [lTransferSlope,div_mul_cancel₀ _ hypos.ne']
  have hvc : lTransferSlope v*(7/2-lTransferThreshold v)=7/2-v-lTransferThreshold v := by
    rw [lTransferSlope,div_mul_cancel₀ _ hvpos.ne']
  have he : (lTransferSlope y-lTransferSlope v)*(7/2-lTransferThreshold y)=
      ((7/2-y-lTransferThreshold y)-(7/2-v-lTransferThreshold v))+
        lTransferSlope v*((7/2-lTransferThreshold v)-(7/2-lTransferThreshold y)) := by
    nlinarith only [hyc,hvc]
  have hb : |lTransferSlope y-lTransferSlope v| *(7/2-lTransferThreshold y)≤
      |(7/2-y-lTransferThreshold y)-(7/2-v-lTransferThreshold v)|+
        lTransferSlope v* |(7/2-lTransferThreshold v)-(7/2-lTransferThreshold y)| := by
    calc
      _ = |(lTransferSlope y-lTransferSlope v)*(7/2-lTransferThreshold y)| := by rw [abs_mul,abs_of_pos hypos]
      _ = _ := congrArg abs he
      _ ≤ _ := by
        simpa only [abs_mul,abs_of_nonneg hav0] using
          (abs_add_le ((7/2-y-lTransferThreshold y)-(7/2-v-lTransferThreshold v))
            (lTransferSlope v*((7/2-lTransferThreshold v)-(7/2-lTransferThreshold y))))
  have hm := (mul_le_mul_of_nonneg_left hd hav0).trans
    (mul_le_mul_of_nonneg_right hav.2 (abs_nonneg (y-v)))
  have hhalf := mul_le_mul_of_nonneg_left hdy.1 (abs_nonneg (lTransferSlope y-lTransferSlope v))
  linarith only [hb,hn,hm,hhalf,abs_nonneg (y-v)]

 theorem lTransferLowerHeight_difference {y v z w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hv : v∈Icc (-3 : ℝ) 3)
    (hz : z∈Icc (0 : ℝ) (7/2)) (hw : w∈Icc (0 : ℝ) (7/2)) :
    |lTransferLowerHeight y z-lTransferLowerHeight v w|≤7* |z-w|+128* |y-v| := by
  let a := max 0 (z-lTransferThreshold y)
  let b := max 0 (w-lTransferThreshold v)
  have ht := lTransferThreshold_bounds hv
  have hb0 : 0≤b := le_max_left _ _
  have hb1 : b≤(7/2 : ℝ) := max_le (by norm_num) (by linarith only [hw.2,ht.1])
  have ha := lTransferSlope_bounds hy
  have ha1 : |lTransferSlope y-1|≤6 := abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hs := lTransferSlope_difference hy hv
  have hh := lTransferThreshold_difference y v
  have hm : |a-b|≤|z-w|+|y-v| := by
    have h := abs_max_sub_max_le_max (0 : ℝ) (z-lTransferThreshold y) 0 (w-lTransferThreshold v)
    have hright : max 0 |(z-lTransferThreshold y)-(w-lTransferThreshold v)|=
        |(z-lTransferThreshold y)-(w-lTransferThreshold v)| := max_eq_right (abs_nonneg _)
    rw [sub_self,abs_zero,hright] at h
    have he : (z-lTransferThreshold y)-(w-lTransferThreshold v)=(z-w)-(lTransferThreshold y-lTransferThreshold v) := by ring
    have hsub := abs_sub_le (z-w) 0 (lTransferThreshold y-lTransferThreshold v)
    simp only [sub_zero,zero_sub,abs_neg] at hsub
    rw [he] at h
    change |a-b|≤|(z-w)-(lTransferThreshold y-lTransferThreshold v)| at h
    linarith only [h,hsub,hh]
  have he : lTransferLowerHeight y z-lTransferLowerHeight v w=
      (z-w)+(lTransferSlope y-1)*(a-b)+(lTransferSlope y-lTransferSlope v)*b := by
    unfold lTransferLowerHeight
    dsimp only [a,b]
    ring
  have htri := (abs_add_le ((z-w)+(lTransferSlope y-1)*(a-b)) ((lTransferSlope y-lTransferSlope v)*b)).trans
    (add_le_add (abs_add_le (z-w) ((lTransferSlope y-1)*(a-b))) (le_refl _))
  rw [←he,abs_mul,abs_mul,abs_of_nonneg hb0] at htri
  have hterm1 := (mul_le_mul_of_nonneg_right ha1 (abs_nonneg (a-b))).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ)≤6))
  have hterm2 := (mul_le_mul_of_nonneg_left hb1 (abs_nonneg (lTransferSlope y-lTransferSlope v))).trans
    (mul_le_mul_of_nonneg_right hs (by norm_num : (0 : ℝ)≤7/2))
  linarith only [htri,hterm1,hterm2,abs_nonneg (y-v)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferSlope_difference
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_difference
