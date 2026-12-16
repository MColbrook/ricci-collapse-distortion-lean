module

public import RicciVerification.GrushinHorizontalSectionFamily

/-! Explicit closed height contraction used by the reflected angular
family. Its endpoint, reflection, cap and true parameter-metric bounds are
proved for actual closed intervals. This scalar contraction alone is not
a physical shell or an angular isotopy. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 abbrev AngularContractionTime := Icc (0 : ℝ) 1

 def foldedHorizontalHeight (z : HorizontalLevel) : ℝ := min (z : ℝ) (7-(z : ℝ))

 theorem foldedHorizontalHeight_bounds (z : HorizontalLevel) :
    0≤foldedHorizontalHeight z ∧ foldedHorizontalHeight z≤7 := by
  exact ⟨le_min z.property.1 (by linarith only [z.property.2]),(min_le_left _ _).trans z.property.2⟩

 theorem foldedHorizontalHeight_difference (z w : HorizontalLevel) :
    |foldedHorizontalHeight z-foldedHorizontalHeight w|≤dist z w := by
  have h := abs_min_sub_min_le_max (z : ℝ) (7-(z : ℝ)) (w : ℝ) (7-(w : ℝ))
  rw [show (7-(z : ℝ))-(7-(w : ℝ))=-((z : ℝ)-(w : ℝ)) by ring,abs_neg,max_self] at h
  exact h

 def reflectedHeightIndex (s : AngularContractionTime) (z : HorizontalLevel) : HorizontalLevel :=
    ⟨(1-(s : ℝ))*foldedHorizontalHeight z,by
      have hb := foldedHorizontalHeight_bounds z
      have hf : 0≤1-(s : ℝ) := by linarith only [s.property.2]
      refine ⟨mul_nonneg hf hb.1,?_⟩
      calc
        _ ≤ 1*foldedHorizontalHeight z := mul_le_mul_of_nonneg_right (by linarith only [s.property.1]) hb.1
        _ = foldedHorizontalHeight z := one_mul _
        _ ≤ 7 := hb.2⟩

 theorem reflectedHeightIndex_le_folded (s : AngularContractionTime) (z : HorizontalLevel) :
    (reflectedHeightIndex s z : ℝ)≤foldedHorizontalHeight z := by
  have h := mul_le_mul_of_nonneg_right (show 1-(s : ℝ)≤1 by linarith only [s.property.1])
    (foldedHorizontalHeight_bounds z).1
  change (1-(s : ℝ))*foldedHorizontalHeight z≤foldedHorizontalHeight z
  simpa only [one_mul] using h

 theorem reflectedHeightIndex_zero (z : HorizontalLevel) :
    (reflectedHeightIndex ⟨0,by norm_num⟩ z : ℝ)=foldedHorizontalHeight z := by
  change (1-(0 : ℝ))*foldedHorizontalHeight z=foldedHorizontalHeight z
  ring

 theorem reflectedHeightIndex_one (z : HorizontalLevel) :
    reflectedHeightIndex ⟨1,by norm_num⟩ z=⟨0,by norm_num⟩ := by
  apply Subtype.ext
  change (1-(1 : ℝ))*foldedHorizontalHeight z=0
  ring

 theorem reflectedHeightIndex_reflection (s : AngularContractionTime) (z : HorizontalLevel) :
    reflectedHeightIndex s (horizontalLevelReflection z)=reflectedHeightIndex s z := by
  apply Subtype.ext
  change (1-(s : ℝ))*min (7-(z : ℝ)) (7-(7-(z : ℝ)))=(1-(s : ℝ))*min (z : ℝ) (7-(z : ℝ))
  rw [show (7 : ℝ)-(7-(z : ℝ))=(z : ℝ) by ring,min_comm]

 theorem reflectedHeightIndex_joint (s t : AngularContractionTime) (z w : HorizontalLevel) :
    dist (reflectedHeightIndex s z) (reflectedHeightIndex t w)≤7*dist s t+dist z w := by
  have hb := foldedHorizontalHeight_bounds w
  have hf0 : 0≤1-(s : ℝ) := by linarith only [s.property.2]
  have hf1 : 1-(s : ℝ)≤1 := by linarith only [s.property.1]
  have hd := foldedHorizontalHeight_difference z w
  have ha : |1-(s : ℝ)|≤1 := by rw [abs_of_nonneg hf0];exact hf1
  have hw : |foldedHorizontalHeight w|≤7 := by rw [abs_of_nonneg hb.1];exact hb.2
  have hst : |(t : ℝ)-(s : ℝ)|=dist s t := by
    change |(t : ℝ)-(s : ℝ)|=|(s : ℝ)-(t : ℝ)|
    exact abs_sub_comm _ _
  have h0 := mul_le_mul ha hd (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
  have h1 := mul_le_mul_of_nonneg_left hw (abs_nonneg ((t : ℝ)-(s : ℝ)))
  rw [hst] at h1
  change |(1-(s : ℝ))*foldedHorizontalHeight z-(1-(t : ℝ))*foldedHorizontalHeight w|≤_
  rw [show (1-(s : ℝ))*foldedHorizontalHeight z-(1-(t : ℝ))*foldedHorizontalHeight w=
      (1-(s : ℝ))*(foldedHorizontalHeight z-foldedHorizontalHeight w)+
        ((t : ℝ)-(s : ℝ))*foldedHorizontalHeight w by ring]
  have ht := abs_add_le ((1-(s : ℝ))*(foldedHorizontalHeight z-foldedHorizontalHeight w))
    (((t : ℝ)-(s : ℝ))*foldedHorizontalHeight w)
  rw [abs_mul,abs_mul,hst] at ht
  linarith only [ht,h0,h1]

 theorem reflectedHeightIndex_joint_lipschitz : LipschitzWith 8
    (fun p : AngularContractionTime×HorizontalLevel => reflectedHeightIndex p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := reflectedHeightIndex_joint p.1 q.1 p.2 q.2
  have hs : dist p.1 q.1≤dist p q := by change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_left _ _
  have hz : dist p.2 q.2≤dist p q := by change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ)≤7)
  change dist (reflectedHeightIndex p.1 p.2) (reflectedHeightIndex q.1 q.2)≤(8 : ℝ)*dist p q
  linarith only [h,hm,hz]

 theorem reflectedHeightIndex_joint_continuous :
    Continuous (fun p : AngularContractionTime×HorizontalLevel => reflectedHeightIndex p.1 p.2) :=
    reflectedHeightIndex_joint_lipschitz.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.foldedHorizontalHeight_bounds
#print axioms RicciVerification.Grushin.Wu.foldedHorizontalHeight_difference
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_le_folded
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_zero
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_one
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_reflection
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_joint
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_joint_continuous
