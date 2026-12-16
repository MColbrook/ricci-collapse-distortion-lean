module

public import RicciVerification.GrushinTaperedHorizontalFamily
public import RicciVerification.GrushinAmbientExtension

/-! A genuine labelled-square homeomorphism onto each ACTUAL centered
horizontal section. True Euclidean source embedding and the constructed
original horizontal tube chart pay both metric directions, injectivity and
all source preimages. Same-dimensional canonical invariance of domain then
pays ambient-frontier correspondence; no boundary identification is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def horizontalSquareParameter {r : ℝ} (hr : r≤3/7) (p : referenceSectionRectangle r r 0) : parameterCylinder :=
    ⟨stripPoint ((p : CrossSpace) 0) ((p : CrossSpace) 1) 0,by
      have ha : |(p : CrossSpace) 0|≤r := p.property.1
      have hb : |(p : CrossSpace) 1|≤r := by simpa only [sub_zero] using p.property.2
      refine ⟨?_,?_,by norm_num [stripPoint]⟩
      · change (p : CrossSpace) 0∈Icc (-3/7 : ℝ) (3/7)
        exact ⟨by linarith only [(abs_le.mp ha).1,hr],(abs_le.mp ha).2.trans hr⟩
      · change (p : CrossSpace) 1∈Icc (-3/7 : ℝ) (3/7)
        exact ⟨by linarith only [(abs_le.mp hb).1,hr],(abs_le.mp hb).2.trans hr⟩⟩

 theorem horizontalSquareParameter_cross {r : ℝ} (hr : r≤3/7) (p : referenceSectionRectangle r r 0) :
    crossCoordinates (horizontalSquareParameter hr p : UnitSpace)=(p : CrossSpace) := by
  ext d;fin_cases d <;> rfl

 theorem horizontalSquareParameter_isometry {r : ℝ} (hr : r≤3/7) : Isometry (horizontalSquareParameter hr) := by
  apply Isometry.of_dist_eq
  intro p q
  change dist (joinCrossHeight (p : CrossSpace) 0) (joinCrossHeight (q : CrossSpace) 0)=dist (p : CrossSpace) (q : CrossSpace)
  exact dist_joinCrossHeight_same_height _ _ _

 def horizontalSquarePoint {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (p : referenceSectionRectangle r r 0) : CrossSpace :=
    originalHorizontalPoint (horizontalSquareParameter hr p) z-originalHorizontalPoint zeroLabelParameter z

 theorem horizontalSquarePoint_mem {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (p : referenceSectionRectangle r r 0) : horizontalSquarePoint hr z p∈centeredOriginalHorizontalSection r z := by
  refine ⟨horizontalSquareParameter hr p,?_,rfl⟩
  exact ⟨p.property.1,by change |(p : CrossSpace) 1|≤r;simpa only [sub_zero] using p.property.2⟩

 theorem horizontalSquarePoint_lipschitz {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel) :
    LipschitzWith 40000000 (horizontalSquarePoint hr z) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := (originalHorizontalPoint_label_lipschitz z).dist_le_mul
    (horizontalSquareParameter hr p) (horizontalSquareParameter hr q)
  rw [(horizontalSquareParameter_isometry hr).dist_eq p q] at h
  have he : dist (horizontalSquarePoint hr z p) (horizontalSquarePoint hr z q)=
      dist (originalHorizontalPoint (horizontalSquareParameter hr p) z)
        (originalHorizontalPoint (horizontalSquareParameter hr q) z) := by
    change ‖(originalHorizontalPoint (horizontalSquareParameter hr p) z-originalHorizontalPoint zeroLabelParameter z)-
      (originalHorizontalPoint (horizontalSquareParameter hr q) z-originalHorizontalPoint zeroLabelParameter z)‖=_
    rw [dist_eq_norm]
    congr 1
    abel
  rw [he]
  exact h

 theorem horizontalSquarePoint_lower {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (p q : referenceSectionRectangle r r 0) :
    dist p q≤(14449*1272*12773)*dist (horizontalSquarePoint hr z p) (horizontalSquarePoint hr z q) := by
  have h := iHorizontalTubeChart_lower (δ:=99/100) (by norm_num) (by norm_num)
    (horizontalSourceAt (horizontalSquareParameter hr p) z) (horizontalSourceAt (horizontalSquareParameter hr q) z)
  rw [horizontalSourceAt_label_dist,horizontalSquareParameter_cross,horizontalSquareParameter_cross] at h
  rw [←originalHorizontalPoint_lift,←originalHorizontalPoint_lift,dist_joinCrossHeight_same_height] at h
  rw [show (14449*1272)*(1+(1+128*(99/100 : ℝ))/(1-99/100))=14449*1272*12773 by norm_num] at h
  change dist (p : CrossSpace) (q : CrossSpace)≤(14449*1272*12773)*_ at h
  have he : dist (horizontalSquarePoint hr z p) (horizontalSquarePoint hr z q)=
      dist (originalHorizontalPoint (horizontalSquareParameter hr p) z)
        (originalHorizontalPoint (horizontalSquareParameter hr q) z) := by
    change ‖(originalHorizontalPoint (horizontalSquareParameter hr p) z-originalHorizontalPoint zeroLabelParameter z)-
      (originalHorizontalPoint (horizontalSquareParameter hr q) z-originalHorizontalPoint zeroLabelParameter z)‖=_
    rw [dist_eq_norm]
    congr 1
    abel
  rw [he]
  exact h

 theorem horizontalSquarePoint_injective {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel) :
    Function.Injective (horizontalSquarePoint hr z) := by
  intro p q he
  apply dist_eq_zero.mp
  have h := horizontalSquarePoint_lower hr z p q
  rw [he,dist_self,mul_zero] at h
  exact le_antisymm h dist_nonneg

 theorem horizontalSquarePoint_surjective {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (v : CrossSpace) (hv : v∈centeredOriginalHorizontalSection r z) :
    ∃p : referenceSectionRectangle r r 0,horizontalSquarePoint hr z p=v := by
  obtain ⟨q,hq,rfl⟩ := hv
  let p : referenceSectionRectangle r r 0 := ⟨crossCoordinates (q : UnitSpace),by
    refine ⟨hq.1,?_⟩
    change |(q : UnitSpace) 1-0|≤r
    simpa only [sub_zero] using hq.2⟩
  refine ⟨p,?_⟩
  have he : horizontalSourceAt (horizontalSquareParameter hr p) z=horizontalSourceAt q z := by
    apply Subtype.ext
    ext d
    fin_cases d <;> rfl
  change originalHorizontalPoint (horizontalSquareParameter hr p) z-originalHorizontalPoint zeroLabelParameter z=
    originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z
  unfold originalHorizontalPoint
  rw [he]

 theorem referenceSectionRectangle_square_isCompact {r : ℝ} (hr : 0≤r) :
    IsCompact (referenceSectionRectangle r r 0) := by
  have h0 : Continuous (fun p : CrossSpace => |p 0|) := by fun_prop
  have h1 : Continuous (fun p : CrossSpace => |p 1-0|) := by fun_prop
  have hclosed : IsClosed (referenceSectionRectangle r r 0) :=
    (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)
  have hsub : referenceSectionRectangle r r 0⊆closedBall (0 : CrossSpace) (2*r) := by
    intro p hp
    have h := referenceSectionRectangle_outer hr (le_refl r) hp
    have he : referenceBendPlane (0,0)=(0 : CrossSpace) := by ext d;fin_cases d <;> rfl
    simpa only [he,mem_closedBall] using h
  exact (isCompact_closedBall (0 : CrossSpace) (2*r)).of_isClosed_subset hclosed hsub

 def horizontalSquareHomeomorph {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7) (z : HorizontalLevel) :
    referenceSectionRectangle r r 0≃ₜcenteredOriginalHorizontalSection r z := by
  letI : CompactSpace (referenceSectionRectangle r r 0) :=
    isCompact_iff_compactSpace.mp (referenceSectionRectangle_square_isCompact hr0)
  let f : C(referenceSectionRectangle r r 0,centeredOriginalHorizontalSection r z) :=
    ⟨fun p => ⟨horizontalSquarePoint hr z p,horizontalSquarePoint_mem hr z p⟩,
      (horizontalSquarePoint_lipschitz hr z).continuous.subtype_mk _⟩
  have hi : Function.Injective f := by
    intro p q he
    exact horizontalSquarePoint_injective hr z (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨p,hp⟩ := horizontalSquarePoint_surjective hr z (v : CrossSpace) v.property
    exact ⟨p,Subtype.ext hp⟩
  exact IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨f.continuous,hi,hs⟩)

 theorem horizontalSquareHomeomorph_apply {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7) (z : HorizontalLevel)
    (p : referenceSectionRectangle r r 0) :
    (horizontalSquareHomeomorph hr0 hr z p : CrossSpace)=horizontalSquarePoint hr z p := rfl

 theorem horizontalSquareHomeomorph_frontier_iff {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7) (z : HorizontalLevel)
    (p : referenceSectionRectangle r r 0) :
    (p : CrossSpace)∈frontier (referenceSectionRectangle r r 0) ↔
      (horizontalSquareHomeomorph hr0 hr z p : CrossSpace)∈frontier (centeredOriginalHorizontalSection r z) := by
  let H := horizontalSquareHomeomorph hr0 hr z
  constructor
  · intro hp
    exact subsetHomeomorph_preimage_frontier H.symm p hp
  · intro hp
    have h := subsetHomeomorph_preimage_frontier H (H p) hp
    rw [Homeomorph.symm_apply_apply] at h
    exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalSquareParameter_cross
#print axioms RicciVerification.Grushin.Wu.horizontalSquareParameter_isometry
#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_mem
#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_lipschitz
#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_lower
#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_injective
#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_surjective
#print axioms RicciVerification.Grushin.Wu.referenceSectionRectangle_square_isCompact
#print axioms RicciVerification.Grushin.Wu.horizontalSquareHomeomorph
#print axioms RicciVerification.Grushin.Wu.horizontalSquareHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.horizontalSquareHomeomorph_frontier_iff
