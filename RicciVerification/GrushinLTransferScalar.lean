module

public import RicciVerification.GrushinLTransferCertificates

/-! Explicit threshold and slope for a quantitative marked I-to-L transfer.
The threshold has exact margin1/28 below the miter plane. On y in[-3,3]
its value is in[13/28,3] and the upper branch slope is in[1/85,7].
These scalar facts do not assume an ambient or marked tube extension. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferThreshold (y : ℝ) : ℝ := min 3 (7/2-y-1/28)
 def lTransferSlope (y : ℝ) : ℝ :=
    (7/2-y-lTransferThreshold y)/(7/2-lTransferThreshold y)

 theorem lTransferThreshold_bounds {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    (13/28 : ℝ)≤lTransferThreshold y ∧ lTransferThreshold y≤3 := by
  constructor
  · apply le_min
    · norm_num
    · linarith only [hy.2]
  · exact min_le_left _ _

 theorem lTransferThreshold_denominator_bounds {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    (1/2 : ℝ)≤7/2-lTransferThreshold y ∧ 7/2-lTransferThreshold y≤85/28 := by
  have h := lTransferThreshold_bounds hy
  constructor <;> linarith only [h.1,h.2]

 theorem lTransferSlope_bounds {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    (1/85 : ℝ)≤lTransferSlope y ∧ lTransferSlope y≤7 := by
  have ht := lTransferThreshold_bounds hy
  have hd := lTransferThreshold_denominator_bounds hy
  have hp : 0<7/2-lTransferThreshold y := by linarith only [hd.1]
  have hw : lTransferThreshold y≤7/2-y-1/28 := min_le_right _ _
  unfold lTransferSlope
  constructor
  · apply (le_div_iff₀ hp).2
    linarith only [hw,hd.2]
  · apply (div_le_iff₀ hp).2
    linarith only [ht.2,hy.1]

 theorem lTransferThreshold_eq_three {y : ℝ} (hy : y≤13/28) : lTransferThreshold y=3 := by
  apply min_eq_left
  linarith only [hy]

 theorem continuous_lTransferThreshold : Continuous lTransferThreshold := by
  unfold lTransferThreshold
  fun_prop

 theorem continuous_lTransferSlope : Continuous lTransferSlope := by
  unfold lTransferSlope
  apply Continuous.div
  · exact (continuous_const.sub continuous_id).sub continuous_lTransferThreshold
  · exact continuous_const.sub continuous_lTransferThreshold
  · intro y
    have ht : lTransferThreshold y≤3 := min_le_left _ _
    linarith only [ht]

 theorem lTransferThreshold_difference (y v : ℝ) :
    |lTransferThreshold y-lTransferThreshold v|≤|y-v| := by
  have h := abs_min_sub_min_le_max (3 : ℝ) (7/2-y-1/28) 3 (7/2-v-1/28)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at h
  have he : |(7/2-y-1/28)-(7/2-v-1/28)|=|y-v| := by
    rw [show (7/2-y-1/28)-(7/2-v-1/28)=-(y-v) by ring,abs_neg]
  rw [he] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferThreshold
#print axioms RicciVerification.Grushin.Wu.lTransferSlope
#print axioms RicciVerification.Grushin.Wu.lTransferThreshold_bounds
#print axioms RicciVerification.Grushin.Wu.lTransferThreshold_denominator_bounds
#print axioms RicciVerification.Grushin.Wu.lTransferSlope_bounds
#print axioms RicciVerification.Grushin.Wu.lTransferThreshold_eq_three
#print axioms RicciVerification.Grushin.Wu.continuous_lTransferThreshold
#print axioms RicciVerification.Grushin.Wu.continuous_lTransferSlope
#print axioms RicciVerification.Grushin.Wu.lTransferThreshold_difference
