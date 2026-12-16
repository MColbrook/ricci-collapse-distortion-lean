module

public import RicciVerification.GrushinMixedFibreChartMarks
public import RicciVerification.GrushinMixedFibreChartBounds

/-! Actual horizontal-height chart of the WHOLE original deformed I tube.
Every point of its source cylinder carries the original transverse labels,
and its physical height is exactly source height/7. This is obtained from
the actual inverse height chart, with proved uniform bilateral L2 bounds.
Same-label reflection is retained. No radial visibility, angular map,
complementary shell or infinite embedding is asserted. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iHorizontalTubeChart {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) : UnitSpace :=
    iOriginalHeightHomeomorph hδ0.le hδ1
      (iClosedStripSystem.gluedHomeomorph ((iMixedFibreChart hδ0 hδ1).symm q))

 theorem continuous_iHorizontalTubeChart {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    Continuous (iHorizontalTubeChart hδ0 hδ1) := by
  exact (iOriginalHeightHomeomorph hδ0.le hδ1).continuous.comp
    (continuous_subtype_val.comp (iClosedStripSystem.gluedHomeomorph.continuous.comp
      (iMixedFibreChart hδ0 hδ1).symm.continuous))

 theorem iHorizontalTubeChart_height {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iHorizontalTubeChart hδ0 hδ1 q 2=(q : UnitSpace) 2/7 := by
  change iMixedParameterHeight hδ0.le hδ1 ((iMixedFibreChart hδ0 hδ1).symm q)=(q : UnitSpace) 2/7
  exact iMixedFibreChart_inverse_height hδ0 hδ1 q

 theorem iHorizontalTubeChart_reflection {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iHorizontalTubeChart hδ0 hδ1 (parameterReflection q)=iBlockReflection (iHorizontalTubeChart hδ0 hδ1 q) := by
  unfold iHorizontalTubeChart
  rw [iMixedFibreChart_inverse_reflection]
  exact iOriginalHeightHomeomorph_glued_reflection hδ0.le hδ1 ((iMixedFibreChart hδ0 hδ1).symm q)

 theorem iHorizontalTubeChart_range {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    Set.range (iHorizontalTubeChart hδ0 hδ1)=iOriginalHeightHomeomorph hδ0.le hδ1 '' iThickCore := by
  apply Set.Subset.antisymm
  · rintro y ⟨q,rfl⟩
    exact ⟨iClosedStripSystem.gluedHomeomorph ((iMixedFibreChart hδ0 hδ1).symm q),
      (iClosedStripSystem.gluedHomeomorph ((iMixedFibreChart hδ0 hδ1).symm q)).property,rfl⟩
  · rintro y ⟨q,hq,rfl⟩
    refine ⟨iMixedFibreChart hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph.symm ⟨q,hq⟩),?_⟩
    unfold iHorizontalTubeChart
    rw [Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]

 theorem iHorizontalTubeChart_upper {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (x y : parameterCylinder) :
    dist (iHorizontalTubeChart hδ0 hδ1 x) (iHorizontalTubeChart hδ0 hδ1 y)≤
      (2064*(1+14449/δ))*dist x y := by
  let u := (iMixedFibreChart hδ0 hδ1).symm x
  let v := (iMixedFibreChart hδ0 hδ1).symm y
  change dist (iOriginalHeightHomeomorph hδ0.le hδ1 (iClosedStripSystem.gluedHomeomorph u))
    (iOriginalHeightHomeomorph hδ0.le hδ1 (iClosedStripSystem.gluedHomeomorph v))≤_
  calc
    _ ≤ 258*dist (iClosedStripSystem.gluedHomeomorph u : UnitSpace)
        (iClosedStripSystem.gluedHomeomorph v : UnitSpace) := iOriginalHeightHomeomorph_upper hδ0.le hδ1 _ _
    _ ≤ 258*(8*dist u v) := mul_le_mul_of_nonneg_left (iCore_forward_bound u v) (by norm_num)
    _ ≤ 258*(8*((1+14449/δ)*dist x y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (iMixedFibreChart_inverse_bound hδ0 hδ1 x y) (by norm_num)) (by norm_num)
    _ = _ := by ring

 theorem iHorizontalTubeChart_lower {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (x y : parameterCylinder) :
    dist x y≤((14449*1272)*(1+(1+128*δ)/(1-δ)))*
      dist (iHorizontalTubeChart hδ0 hδ1 x) (iHorizontalTubeChart hδ0 hδ1 y) := by
  let u := (iMixedFibreChart hδ0 hδ1).symm x
  let v := (iMixedFibreChart hδ0 hδ1).symm y
  have hchart := iMixedFibreChartMap_upper hδ0.le hδ1
    ((iMixedFibreChart hδ0 hδ1).symm x) ((iMixedFibreChart hδ0 hδ1).symm y)
  rw [←iMixedFibreChart_apply hδ0 hδ1,←iMixedFibreChart_apply hδ0 hδ1,
    Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at hchart
  have hcore : dist u v≤1272*dist (iClosedStripSystem.gluedHomeomorph u : UnitSpace)
      (iClosedStripSystem.gluedHomeomorph v : UnitSpace) := by
    simpa only [Homeomorph.symm_apply_apply,Subtype.dist_eq] using
      iCore_inverse_bound (iClosedStripSystem.gluedHomeomorph u) (iClosedStripSystem.gluedHomeomorph v)
  have hambient := iOriginalHeightHomeomorph_lower hδ0.le hδ1
    (iClosedStripSystem.gluedHomeomorph u) (iClosedStripSystem.gluedHomeomorph v)
  calc
    _ ≤ 14449*dist u v := hchart
    _ ≤ 14449*(1272*dist (iClosedStripSystem.gluedHomeomorph u : UnitSpace)
        (iClosedStripSystem.gluedHomeomorph v : UnitSpace)) := mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ ≤ 14449*(1272*((1+(1+128*δ)/(1-δ))*
        dist (iHorizontalTubeChart hδ0 hδ1 x) (iHorizontalTubeChart hδ0 hδ1 y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hambient (by norm_num)) (by norm_num)
    _ = _ := by ring

 theorem iHorizontalTubeChart_injective {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    Function.Injective (iHorizontalTubeChart hδ0 hδ1) := by
  intro x y he
  apply dist_eq_zero.mp
  have h := iHorizontalTubeChart_lower hδ0 hδ1 x y
  rw [he,dist_self,mul_zero] at h
  exact le_antisymm h dist_nonneg

 theorem iHorizontalTubeChart_bilateral {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    ∃C : ℝ,1≤C ∧ ∀x y : parameterCylinder,
      dist (iHorizontalTubeChart hδ0 hδ1 x) (iHorizontalTubeChart hδ0 hδ1 y)≤C*dist x y ∧
      dist x y≤C*dist (iHorizontalTubeChart hδ0 hδ1 x) (iHorizontalTubeChart hδ0 hδ1 y) := by
  let U : ℝ := 2064*(1+14449/δ)
  let V : ℝ := (14449*1272)*(1+(1+128*δ)/(1-δ))
  let C := max 1 (max U V)
  have hU : U≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hV : V≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro x y
  exact ⟨(iHorizontalTubeChart_upper hδ0 hδ1 x y).trans (mul_le_mul_of_nonneg_right hU dist_nonneg),
    (iHorizontalTubeChart_lower hδ0 hδ1 x y).trans (mul_le_mul_of_nonneg_right hV dist_nonneg)⟩

 theorem iHorizontalTubeChart_range_isCompact {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    IsCompact (Set.range (iHorizontalTubeChart hδ0 hδ1)) := by
  letI : CompactSpace parameterCylinder := isCompact_iff_compactSpace.mp parameterCylinder_isCompact
  exact isCompact_range (continuous_iHorizontalTubeChart hδ0 hδ1)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.continuous_iHorizontalTubeChart
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_height
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_reflection
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_range
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_upper
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_lower
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_injective
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_bilateral
#print axioms RicciVerification.Grushin.Wu.iHorizontalTubeChart_range_isCompact
