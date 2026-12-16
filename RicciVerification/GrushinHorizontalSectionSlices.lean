module

public import RicciVerification.GrushinHorizontalSectionFamily

/-! Literal slice identification for the ACTUAL original label-restricted
I tube after the coefficient99/100 height homeomorphism. The family from
HorizontalSectionFamily is proved to be its full physical horizontal slice,
not merely a parametrized subset. Chart and inverse preserve the entire
transverse label square. No kernel-ball or shell conclusion is inferred. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem horizontalLabelDomain_congr {x y : parameterCylinder}
    (h : crossCoordinates (x : UnitSpace)=crossCoordinates (y : UnitSpace)) (r : ℝ) :
    x∈horizontalLabelDomain r ↔ y∈horizontalLabelDomain r := by
  have h0 := congrArg (fun v : CrossSpace => v 0) h
  have h1 := congrArg (fun v : CrossSpace => v 1) h
  change (x : UnitSpace) 0=(y : UnitSpace) 0 at h0
  change (x : UnitSpace) 1=(y : UnitSpace) 1 at h1
  simp only [horizontalLabelDomain,mem_ofPred_eq,h0,h1]

 theorem iMixedFibreChart_mem_horizontalLabelDomain {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (r : ℝ) (q : parameterCylinder) :
    iMixedFibreChart hδ0 hδ1 q∈horizontalLabelDomain r ↔ q∈horizontalLabelDomain r := by
  rw [iMixedFibreChart_apply hδ0 hδ1]
  exact horizontalLabelDomain_congr (iMixedFibreChartMap_cross hδ0.le hδ1 q) r

 theorem iMixedFibreChart_inverse_mem_horizontalLabelDomain {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (r : ℝ) (q : parameterCylinder) :
    (iMixedFibreChart hδ0 hδ1).symm q∈horizontalLabelDomain r ↔ q∈horizontalLabelDomain r :=
  horizontalLabelDomain_congr (iMixedFibreChart_inverse_cross hδ0 hδ1 q) r

 theorem horizontalSourceAt_mem_horizontalLabelDomain (r : ℝ) (q : parameterCylinder)
    (z : HorizontalLevel) :
    horizontalSourceAt q z∈horizontalLabelDomain r ↔ q∈horizontalLabelDomain r := by
  apply horizontalLabelDomain_congr
  rfl

 theorem horizontalSourceAt_eq_of_height (q : parameterCylinder) (z : HorizontalLevel)
    (h : (q : UnitSpace) 2=7*(z : ℝ)) : horizontalSourceAt q z=q := by
  apply Subtype.ext
  ext k
  fin_cases k
  · rfl
  · rfl
  · exact h.symm

 def uncenteredOriginalHorizontalSection (r : ℝ) (z : HorizontalLevel) : Set CrossSpace :=
    (fun q : parameterCylinder => originalHorizontalPoint q z) '' horizontalLabelDomain r

 def deformedOriginalLabelTube (r : ℝ) : Set UnitSpace :=
    (fun q : parameterCylinder => iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iClosedStripSystem.gluedHomeomorph q : UnitSpace)) '' horizontalLabelDomain r

 theorem uncenteredOriginalHorizontalSection_slice_iff (r : ℝ) (z : HorizontalLevel) (v : CrossSpace) :
    v∈uncenteredOriginalHorizontalSection r z ↔ joinCrossHeight v z∈deformedOriginalLabelTube r := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    let p := (iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num)).symm (horizontalSourceAt q z)
    have hp : p∈horizontalLabelDomain r :=
      (iMixedFibreChart_inverse_mem_horizontalLabelDomain (δ:=99/100) (by norm_num) (by norm_num)
        r (horizontalSourceAt q z)).2 ((horizontalSourceAt_mem_horizontalLabelDomain r q z).2 hq)
    refine ⟨p,hp,?_⟩
    exact (originalHorizontalPoint_lift q z).symm
  · rintro ⟨p,hp,he⟩
    let K := iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num)
    let q := K p
    have hq : q∈horizontalLabelDomain r :=
      (iMixedFibreChart_mem_horizontalLabelDomain (δ:=99/100) (by norm_num) (by norm_num) r p).2 hp
    have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) p=(z : ℝ) := by
      have hh := congrArg (fun x : UnitSpace => x 2) he
      exact hh
    have hh : (q : UnitSpace) 2=7*(z : ℝ) := by
      have hh := iMixedFibreChartMap_height (δ:=99/100) (by norm_num) (by norm_num) p
      change (q : UnitSpace) 2=7*iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) p at hh
      rw [hg] at hh
      exact hh
    refine ⟨q,hq,?_⟩
    change originalHorizontalPoint q z=v
    unfold originalHorizontalPoint
    rw [horizontalSourceAt_eq_of_height q z hh]
    change crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iClosedStripSystem.gluedHomeomorph (K.symm (K p))))=v
    rw [Homeomorph.symm_apply_apply]
    exact (congrArg crossCoordinates he).trans (crossCoordinates_joinCrossHeight v z)

 theorem centeredOriginalHorizontalSection_slice_iff (r : ℝ) (z : HorizontalLevel) (u : CrossSpace) :
    u∈centeredOriginalHorizontalSection r z ↔
      joinCrossHeight (u+originalHorizontalPoint zeroLabelParameter z) z∈deformedOriginalLabelTube r := by
  rw [←uncenteredOriginalHorizontalSection_slice_iff]
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q,hq,?_⟩
    exact (sub_add_cancel _ _).symm
  · rintro ⟨q,hq,he⟩
    refine ⟨q,hq,?_⟩
    change originalHorizontalPoint q z=u+originalHorizontalPoint zeroLabelParameter z at he
    change originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z=u
    rw [he]
    abel

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalLabelDomain_congr
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_mem_horizontalLabelDomain
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_inverse_mem_horizontalLabelDomain
#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_mem_horizontalLabelDomain
#print axioms RicciVerification.Grushin.Wu.horizontalSourceAt_eq_of_height
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_slice_iff
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_slice_iff
