module

public import RicciVerification.GrushinHorizontalTubeChart
public import RicciVerification.GrushinKernelGaugeFamily

/-! Actual same-label horizontal families from the constructed ORIGINAL
I tube chart, at the concrete coefficient99/100. Point-matching bounds are
proved for these real families, including after axis centering. Their
compactness and boundedness are paid. The final gauge statement still
requires the ACTUAL common kernel-ball geometry, explicitly and only.
No physical-interface kernel, angular map or shell is assumed discharged. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 abbrev HorizontalLevel := Icc (0 : ℝ) 7

 def horizontalLevelReflection (z : HorizontalLevel) : HorizontalLevel :=
    ⟨7-z,⟨by linarith [z.property.2],by linarith [z.property.1]⟩⟩

 theorem horizontalLevelReflection_involution (z : HorizontalLevel) :
    horizontalLevelReflection (horizontalLevelReflection z)=z := by
  apply Subtype.ext
  change (7 : ℝ)-(7-(z : ℝ))=(z : ℝ)
  ring

 def horizontalSourceAt (q : parameterCylinder) (z : HorizontalLevel) : parameterCylinder :=
    parameterFibreAt q ⟨7*z,⟨by linarith [z.property.1],by linarith [z.property.2]⟩⟩

 theorem horizontalSourceAt_dist (q : parameterCylinder) (z w : HorizontalLevel) :
    dist (horizontalSourceAt q z) (horizontalSourceAt q w)=7*dist z w := by
  rw [horizontalSourceAt,horizontalSourceAt,parameterFibreAt_dist]
  change |7*(z : ℝ)-7*(w : ℝ)|=7*|(z : ℝ)-(w : ℝ)|
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)]

 theorem horizontalSourceAt_label_dist (q p : parameterCylinder) (z : HorizontalLevel) :
    dist (horizontalSourceAt q z) (horizontalSourceAt p z)=
      dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace)) := by
  change dist (joinCrossHeight (crossCoordinates (q : UnitSpace)) (7*(z : ℝ)))
    (joinCrossHeight (crossCoordinates (p : UnitSpace)) (7*(z : ℝ)))=_
  exact dist_joinCrossHeight_same_height _ _ _

 theorem horizontalSourceAt_reflection (q : parameterCylinder) (z : HorizontalLevel) :
    horizontalSourceAt q (horizontalLevelReflection z)=parameterReflection (horizontalSourceAt q z) := by
  apply Subtype.ext
  ext r
  fin_cases r
  · rfl
  · rfl
  · change 7*(7-(z : ℝ))=49-7*(z : ℝ)
    ring

 def zeroLabelParameter : parameterCylinder := ⟨stripPoint 0 0 0,by norm_num [parameterCylinder,stripPoint]⟩

 def originalHorizontalPoint (q : parameterCylinder) (z : HorizontalLevel) : CrossSpace :=
    crossCoordinates (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q z))

 theorem originalHorizontalPoint_lift (q : parameterCylinder) (z : HorizontalLevel) :
    joinCrossHeight (originalHorizontalPoint q z) z=
      iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q z) := by
  let P := iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q z)
  have h := iHorizontalTubeChart_height (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q z)
  change P 2=(7*(z : ℝ))/7 at h
  have hz : P 2=(z : ℝ) := by nlinarith
  change joinCrossHeight (crossCoordinates P) (z : ℝ)=P
  calc
    _ = joinCrossHeight (crossCoordinates P) (P 2) := congrArg (joinCrossHeight (crossCoordinates P)) hz.symm
    _ = _ := joinCrossHeight_crossCoordinates P

 theorem originalHorizontalPoint_reflection (q : parameterCylinder) (z : HorizontalLevel) :
    originalHorizontalPoint q (horizontalLevelReflection z)=originalHorizontalPoint q z := by
  unfold originalHorizontalPoint
  rw [horizontalSourceAt_reflection,iHorizontalTubeChart_reflection]
  ext r
  fin_cases r <;> rfl

private theorem originalHorizontalPoint_upper (x y : parameterCylinder) :
    dist (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) x)
      (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) y)≤40000000*dist x y := by
  have h := iHorizontalTubeChart_upper (δ:=99/100) (by norm_num) (by norm_num) x y
  have hc : 2064*(1+14449/(99/100 : ℝ))≤40000000 := by norm_num
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

 theorem originalHorizontalPoint_height_bound (q : parameterCylinder) (z w : HorizontalLevel) :
    dist (originalHorizontalPoint q z) (originalHorizontalPoint q w)≤280000000*dist z w := by
  have h := (crossCoordinates_dist_le
    (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q z))
    (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q w))).trans
    (originalHorizontalPoint_upper (horizontalSourceAt q z) (horizontalSourceAt q w))
  rw [horizontalSourceAt_dist] at h
  rw [show (40000000 : ℝ)*(7*dist z w)=280000000*dist z w by ring] at h
  exact h

 theorem originalHorizontalPoint_label_lipschitz (z : HorizontalLevel) :
    LipschitzWith 40000000 (fun q : parameterCylinder => originalHorizontalPoint q z) := by
  apply LipschitzWith.of_dist_le_mul
  intro q p
  have h := (crossCoordinates_dist_le
    (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt q z))
    (iHorizontalTubeChart (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt p z))).trans
    (originalHorizontalPoint_upper (horizontalSourceAt q z) (horizontalSourceAt p z))
  rw [horizontalSourceAt_label_dist] at h
  exact h.trans (mul_le_mul_of_nonneg_left (crossCoordinates_dist_le (q : UnitSpace) (p : UnitSpace)) (by norm_num))

 def horizontalLabelDomain (r : ℝ) : Set parameterCylinder :=
    {q | |(q : UnitSpace) 0|≤r ∧ |(q : UnitSpace) 1|≤r}

 def centeredOriginalHorizontalSection (r : ℝ) (z : HorizontalLevel) : Set CrossSpace :=
    (fun q : parameterCylinder => originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z) '' horizontalLabelDomain r

 theorem horizontalLabelDomain_isCompact (r : ℝ) : IsCompact (horizontalLabelDomain r) := by
  letI : CompactSpace parameterCylinder := isCompact_iff_compactSpace.mp parameterCylinder_isCompact
  have h0 : Continuous (fun q : parameterCylinder => |(q : UnitSpace) 0|) := by fun_prop
  have h1 : Continuous (fun q : parameterCylinder => |(q : UnitSpace) 1|) := by fun_prop
  exact ((isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)).isCompact

 theorem centeredOriginalHorizontalSection_isCompact (r : ℝ) (z : HorizontalLevel) :
    IsCompact (centeredOriginalHorizontalSection r z) := by
  exact (horizontalLabelDomain_isCompact r).image
    ((originalHorizontalPoint_label_lipschitz z).continuous.sub continuous_const)

 theorem centeredOriginalHorizontalSection_vonNBounded (r : ℝ) (z : HorizontalLevel) :
    Bornology.IsVonNBounded ℝ (centeredOriginalHorizontalSection r z) := by
  exact (NormedSpace.isVonNBounded_iff ℝ).mpr (centeredOriginalHorizontalSection_isCompact r z).isBounded

 theorem centeredOriginalHorizontalSection_zero {r : ℝ} (hr : 0≤r) (z : HorizontalLevel) :
    0∈centeredOriginalHorizontalSection r z := by
  refine ⟨zeroLabelParameter,?_,by simp⟩
  constructor
  · change |(0 : ℝ)|≤r
    simpa only [abs_zero] using hr
  · change |(0 : ℝ)|≤r
    simpa only [abs_zero] using hr

 theorem centeredOriginalHorizontalSection_matching (r : ℝ) (z w : HorizontalLevel)
    {u : CrossSpace} (hu : u∈centeredOriginalHorizontalSection r z) :
    ∃v∈centeredOriginalHorizontalSection r w,‖u-v‖≤560000000*dist z w := by
  obtain ⟨q,hq,rfl⟩ := hu
  refine ⟨originalHorizontalPoint q w-originalHorizontalPoint zeroLabelParameter w,⟨q,hq,rfl⟩,?_⟩
  have hq' := originalHorizontalPoint_height_bound q z w
  have h0 := originalHorizontalPoint_height_bound zeroLabelParameter z w
  change ‖originalHorizontalPoint q z-originalHorizontalPoint q w‖≤(280000000 : ℝ)*dist z w at hq'
  change ‖originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w‖≤
    (280000000 : ℝ)*dist z w at h0
  rw [show (originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z)-
      (originalHorizontalPoint q w-originalHorizontalPoint zeroLabelParameter w)=
      (originalHorizontalPoint q z-originalHorizontalPoint q w)-
      (originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hq',h0])

 theorem centeredOriginalHorizontalSection_reflection (r : ℝ) (z : HorizontalLevel) :
    centeredOriginalHorizontalSection r (horizontalLevelReflection z)=centeredOriginalHorizontalSection r z := by
  simp only [centeredOriginalHorizontalSection,originalHorizontalPoint_reflection]

 theorem centeredOriginalHorizontalSection_gauge_joint (r : ℝ) {ρ : ℝ} (hρ : 0<ρ)
    (hball : ∀z,closedBall (0 : CrossSpace) ρ⊆centeredOriginalHorizontalSection r z)
    (hstar : ∀z,∀p∈closedBall (0 : CrossSpace) ρ,StarConvex ℝ p (centeredOriginalHorizontalSection r z))
    (z w : HorizontalLevel) (x y : CrossSpace) :
    |gauge (centeredOriginalHorizontalSection r z) x-gauge (centeredOriginalHorizontalSection r w) y|≤
      ‖x-y‖/ρ+((560000000*dist z w)/ρ)*(‖y‖/ρ) := by
  exact kernelGauge_family_point_difference (centeredOriginalHorizontalSection r) hρ (by norm_num)
    hball hstar (fun z w u hu => centeredOriginalHorizontalSection_matching r z w hu) z w x y

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalLevelReflection_involution
#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_dist
#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_label_dist
#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_reflection
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_lift
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_reflection
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_height_bound
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_label_lipschitz
#print axioms RicciVerification.Grushin.Wu.horizontalLabelDomain_isCompact
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_isCompact
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_vonNBounded
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_zero
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_matching
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_reflection
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_gauge_joint
