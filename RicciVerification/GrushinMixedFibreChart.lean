module

public import RicciVerification.GrushinOriginalFibreHeight

/-! A genuine height reparameterization of the ENTIRE original parameter
cylinder, preserving every transverse label. Existence uses the intermediate
value theorem on each actual labelled fibre; uniqueness uses the proved
strict secant, not a sampled monotonicity assumption. Compact continuous
bijection is converted to a homeomorphism by canonical Mathlib machinery
(Mathlib contributors, Apache-2.0). Quantitative joint bounds follow separately. -/
@[expose] public section
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def parameterFibreAt (q : parameterCylinder) (t : CollarHeight) : parameterCylinder :=
    ⟨stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) t,
      q.property.1,q.property.2.1,t.property⟩

 theorem parameterFibreAt_dist (q : parameterCylinder) (s t : CollarHeight) :
    dist (parameterFibreAt q s) (parameterFibreAt q t)=dist s t := by
  change dist (joinCrossHeight (crossCoordinates (q : UnitSpace)) (s : ℝ))
    (joinCrossHeight (crossCoordinates (q : UnitSpace)) (t : ℝ))=|(s : ℝ)-(t : ℝ)|
  exact dist_joinCrossHeight_same_cross _ _ _

 theorem continuous_parameterFibreAt (q : parameterCylinder) : Continuous (parameterFibreAt q) := by
  exact (Isometry.of_dist_eq (parameterFibreAt_dist q)).continuous

 theorem iMixedParameterHeight_mem {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedParameterHeight hδ0 hδ1 q∈Icc (0 : ℝ) 7 := by
  let q0 := parameterFibreAt q ⟨0,by norm_num⟩
  let q49 := parameterFibreAt q ⟨49,by norm_num⟩
  have hs0 := iMixedParameterHeight_secant hδ0 hδ1 (x:=q0) (y:=q) rfl rfl q.property.2.2.1
  have hs49 := iMixedParameterHeight_secant hδ0 hδ1 (x:=q) (y:=q49) rfl rfl q.property.2.2.2
  rw [iMixedParameterHeight_zero hδ0 hδ1 (q:=q0) rfl] at hs0
  rw [iMixedParameterHeight_top hδ0 hδ1 (q:=q49) rfl] at hs49
  change (δ/7)*((q : UnitSpace) 2-0)≤ iMixedParameterHeight hδ0 hδ1 q-0 at hs0
  change (δ/7)*(49-(q : UnitSpace) 2)≤7-iMixedParameterHeight hδ0 hδ1 q at hs49
  have hc : 0≤δ/7 := div_nonneg hδ0 (by norm_num)
  exact ⟨by nlinarith [mul_nonneg hc q.property.2.2.1],
    by nlinarith [mul_nonneg hc (show 0≤49-(q : UnitSpace) 2 by linarith [q.property.2.2.2])]⟩

 def iMixedFibreChartMap {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) : parameterCylinder :=
    ⟨stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) (7*iMixedParameterHeight hδ0 hδ1 q),
      q.property.1,q.property.2.1,
      ⟨by change 0≤7*iMixedParameterHeight hδ0 hδ1 q
          linarith [(iMixedParameterHeight_mem hδ0 hδ1 q).1],
       by change 7*iMixedParameterHeight hδ0 hδ1 q≤49
          linarith [(iMixedParameterHeight_mem hδ0 hδ1 q).2]⟩⟩

 theorem iMixedFibreChartMap_cross {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    crossCoordinates (iMixedFibreChartMap hδ0 hδ1 q)=crossCoordinates (q : UnitSpace) := by
  change crossCoordinates (joinCrossHeight (crossCoordinates (q : UnitSpace))
    (7*iMixedParameterHeight hδ0 hδ1 q))=crossCoordinates (q : UnitSpace)
  exact crossCoordinates_joinCrossHeight _ _

 theorem iMixedFibreChartMap_height {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    (iMixedFibreChartMap hδ0 hδ1 q : UnitSpace) 2=7*iMixedParameterHeight hδ0 hδ1 q := rfl

 theorem continuous_iMixedFibreChartMap {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    Continuous (iMixedFibreChartMap hδ0 hδ1) := by
  have hg := (iMixedParameterHeight_lipschitz hδ0 hδ1).continuous
  unfold iMixedFibreChartMap
  apply Continuous.subtype_mk
  unfold stripPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

 theorem iMixedFibreChartMap_injective {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    Function.Injective (iMixedFibreChartMap hδ0.le hδ1) := by
  intro x y he
  have h0 := congrArg (fun q : parameterCylinder => (q : UnitSpace) 0) he
  have h1 := congrArg (fun q : parameterCylinder => (q : UnitSpace) 1) he
  have hg := congrArg (fun q : parameterCylinder => (q : UnitSpace) 2) he
  change (x : UnitSpace) 0=(y : UnitSpace) 0 at h0
  change (x : UnitSpace) 1=(y : UnitSpace) 1 at h1
  change 7*iMixedParameterHeight hδ0.le hδ1 x=7*iMixedParameterHeight hδ0.le hδ1 y at hg
  have hδ : 0<δ/7 := div_pos hδ0 (by norm_num)
  have h2 : (x : UnitSpace) 2=(y : UnitSpace) 2 := by
    rcases le_total ((x : UnitSpace) 2) ((y : UnitSpace) 2) with hxy | hyx
    · have h := iMixedParameterHeight_secant hδ0.le hδ1 h0 h1 hxy
      nlinarith
    · have h := iMixedParameterHeight_secant hδ0.le hδ1 h0.symm h1.symm hyx
      nlinarith
  apply Subtype.ext
  ext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

 theorem iMixedFibreChartMap_surjective {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    Function.Surjective (iMixedFibreChartMap hδ0 hδ1) := by
  intro y
  letI : Fact ((0 : ℝ)≤49) := ⟨by norm_num⟩
  let t0 : CollarHeight := ⟨0,by norm_num⟩
  let t49 : CollarHeight := ⟨49,by norm_num⟩
  let f : CollarHeight→ℝ := fun t => iMixedParameterHeight hδ0 hδ1 (parameterFibreAt y t)
  have hf : Continuous f := (iMixedParameterHeight_lipschitz hδ0 hδ1).continuous.comp
    (continuous_parameterFibreAt y)
  have hf0 : f t0=0 := iMixedParameterHeight_zero hδ0 hδ1 rfl
  have hf49 : f t49=7 := iMixedParameterHeight_top hδ0 hδ1 rfl
  have hy : (y : UnitSpace) 2/7∈Icc (f t0) (f t49) := by
    rw [hf0,hf49]
    constructor <;> linarith [y.property.2.2.1,y.property.2.2.2]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show t0≤t49 by change (0 : ℝ)≤49;norm_num) hf.continuousOn hy
  refine ⟨parameterFibreAt y t,Subtype.ext ?_⟩
  ext r
  fin_cases r
  · rfl
  · rfl
  · change 7*f t=(y : UnitSpace) 2
    rw [he]
    ring

 def iMixedFibreChart {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) : parameterCylinder≃ₜparameterCylinder := by
  letI : CompactSpace parameterCylinder := isCompact_iff_compactSpace.mp parameterCylinder_isCompact
  exact IsHomeomorph.homeomorph (iMixedFibreChartMap hδ0.le hδ1)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_iMixedFibreChartMap hδ0.le hδ1,
       iMixedFibreChartMap_injective hδ0 hδ1,iMixedFibreChartMap_surjective hδ0.le hδ1⟩)

 theorem iMixedFibreChart_apply {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedFibreChart hδ0 hδ1 q=iMixedFibreChartMap hδ0.le hδ1 q := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.parameterFibreAt_dist
#print axioms RicciVerification.Grushin.Wu.continuous_parameterFibreAt
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_mem
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_cross
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_height
#print axioms RicciVerification.Grushin.Wu.continuous_iMixedFibreChartMap
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_injective
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_surjective
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_apply
