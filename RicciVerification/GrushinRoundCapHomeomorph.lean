module

public import RicciVerification.GrushinRoundCapMetricBounds
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas

/-! The ACTUAL filled cap is a homeomorphism of the closed round disk
onto the literal closed square. Surjectivity uses the actual continuous
profile along a rotated ray and the intermediate value theorem; no
Jordan curve or ambient extension theorem is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundClosedCapDisk : Set CrossSpace := closedBall 0 1

 def roundClosedCapSquare : Set CrossSpace := {x | crossGauge x≤3}

 theorem roundClosedCapDisk_norm (x : roundClosedCapDisk) : ‖(x : CrossSpace)‖≤1 := by
  simpa only [roundClosedCapDisk,mem_closedBall,dist_zero_right] using x.property

 def roundClosedCapMap (x : roundClosedCapDisk) : roundClosedCapSquare :=
    ⟨roundSolidCapProfile x (roundClosedCapDisk_norm x),
      roundSolidLimit_coherent.profile_bound x (roundClosedCapDisk_norm x)⟩

 theorem continuous_roundClosedCapMap : Continuous roundClosedCapMap := by
  have hc : Continuous (fun x : roundClosedCapDisk => joinCrossHeight (x : CrossSpace) 0) := by
    unfold joinCrossHeight
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop
  have hp : Continuous (fun x : roundClosedCapDisk =>
      roundSolidCapPoint (x : CrossSpace) (roundClosedCapDisk_norm x) false) := hc.subtype_mk _
  have hf := continuous_crossCoordinates.comp ((continuous_roundSolidLimit false).comp hp)
  exact hf.subtype_mk _

 theorem roundClosedCapMap_injective : Function.Injective roundClosedCapMap := by
  intro x y he
  have hv := congrArg (fun q : roundClosedCapSquare => (q : CrossSpace)) he
  apply Subtype.ext
  exact roundSolidCapProfile_injective x y (roundClosedCapDisk_norm x) (roundClosedCapDisk_norm y) hv

 theorem roundClosedCapMap_surjective : Function.Surjective roundClosedCapMap := by
  intro q
  by_cases hq0 : (q : CrossSpace)=0
  · refine ⟨⟨0,by simp [roundClosedCapDisk]⟩,?_⟩
    apply Subtype.ext
    change roundSolidCapProfile 0 _=(q : CrossSpace)
    rw [roundSolidCapProfile_zero,hq0]
  · have hqn : 0<‖(q : CrossSpace)‖ := norm_pos_iff.mpr hq0
    let u : CrossSpace := cornerInverse ((1/‖(q : CrossSpace)‖ : ℝ) • (q : CrossSpace))
    have hcu : cornerRotation u=(1/‖(q : CrossSpace)‖ : ℝ) • (q : CrossSpace) :=
      cornerRotation_inverse _
    have hun : ‖u‖=1 := by
      rw [←cornerRotation_norm u,hcu,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hqn)]
      exact one_div_mul_cancel hqn.ne'
    have hdu : crossGaugeDirection (cornerRotation u)=crossGaugeDirection (q : CrossSpace) := by
      rw [hcu]
      exact crossGaugeDirection_smul_pos _ (one_div_pos.mpr hqn) _
    let t0 : Icc (0 : ℝ) 1 := ⟨0,by norm_num⟩
    let t1 : Icc (0 : ℝ) 1 := ⟨1,by norm_num⟩
    let g : Icc (0 : ℝ) 1 → roundClosedCapDisk := fun t =>
      ⟨(t : ℝ) • u,by
        change dist ((t : ℝ) • u) 0≤1
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,hun,mul_one]
        exact t.property.2⟩
    have hg : Continuous g :=
      (continuous_subtype_val.smul continuous_const).subtype_mk _
    let f : Icc (0 : ℝ) 1 → ℝ := fun t => crossGauge (roundClosedCapMap (g t) : CrossSpace)
    have hf : Continuous f :=
      continuous_crossGauge.comp (continuous_subtype_val.comp (continuous_roundClosedCapMap.comp hg))
    have hf0 : f t0=0 := by
      change crossGauge (roundSolidCapProfile ((0 : ℝ) • u) _)=0
      simp only [zero_smul,roundSolidCapProfile_zero]
      norm_num [crossGauge]
    have hf1 : f t1=3 := by
      change crossGauge (roundSolidCapProfile ((1 : ℝ) • u) _)=3
      simp only [one_smul]
      rw [roundSolidCapProfile_gauge_leaf _ _ (by rw [hun];norm_num),hun]
      norm_num [squareRadius]
    have hq : crossGauge (q : CrossSpace)∈Icc (f t0) (f t1) := by
      rw [hf0,hf1]
      exact ⟨crossGauge_nonneg _,q.property⟩
    obtain ⟨t,_ht,he⟩ := intermediate_value_Icc
      (show t0≤t1 by change (0 : ℝ)≤1;norm_num) hf.continuousOn hq
    have htp : 0<(t : ℝ) := by
      have htne : (t : ℝ)≠0 := by
        intro hz
        have ht0 : t=t0 := Subtype.ext hz
        have hzero : crossGauge (q : CrossSpace)=0 := he.symm.trans (by rw [ht0,hf0])
        exact (crossGauge_pos_of_norm_pos hqn).ne' hzero
      exact lt_of_le_of_ne t.property.1 (Ne.symm htne)
    refine ⟨g t,?_⟩
    apply Subtype.ext
    change roundSolidCapProfile ((t : ℝ) • u) (roundClosedCapDisk_norm (g t))=(q : CrossSpace)
    have he' : crossGauge (roundSolidCapProfile ((t : ℝ) • u) (roundClosedCapDisk_norm (g t)))=
        crossGauge (q : CrossSpace) := he
    rw [roundSolidCapProfile_ray _ _,he',cornerRotation_smul,
      crossGaugeDirection_smul_pos _ htp,hdu,crossGaugeDirection_reconstruct]

 def roundClosedCapEquiv : roundClosedCapDisk≃ roundClosedCapSquare :=
    Equiv.ofBijective roundClosedCapMap ⟨roundClosedCapMap_injective,roundClosedCapMap_surjective⟩

 def roundClosedCapHomeomorph : roundClosedCapDisk≃ₜroundClosedCapSquare := by
  letI : CompactSpace roundClosedCapDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : CrossSpace) 1)
  exact Continuous.homeoOfEquivCompactToT2 (f:=roundClosedCapEquiv) continuous_roundClosedCapMap

 theorem roundClosedCapHomeomorph_apply (x : roundClosedCapDisk) :
    (roundClosedCapHomeomorph x : CrossSpace)=roundSolidCapProfile x (roundClosedCapDisk_norm x) := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundClosedCapDisk
#print axioms RicciVerification.Grushin.Wu.roundClosedCapSquare
#print axioms RicciVerification.Grushin.Wu.roundClosedCapDisk_norm
#print axioms RicciVerification.Grushin.Wu.roundClosedCapMap
#print axioms RicciVerification.Grushin.Wu.continuous_roundClosedCapMap
#print axioms RicciVerification.Grushin.Wu.roundClosedCapMap_injective
#print axioms RicciVerification.Grushin.Wu.roundClosedCapMap_surjective
#print axioms RicciVerification.Grushin.Wu.roundClosedCapEquiv
#print axioms RicciVerification.Grushin.Wu.roundClosedCapHomeomorph
#print axioms RicciVerification.Grushin.Wu.roundClosedCapHomeomorph_apply
