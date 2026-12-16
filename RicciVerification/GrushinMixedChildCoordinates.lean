module

public import RicciVerification.GrushinOriginalFibreHeight
public import RicciVerification.GrushinStripHalfAffine

/-! Actual signed-reference vertical coordinates and physical-height
normalization on EVERY original closed child strip. The real similarity
scale1/7, parameter height49, physical height7 and coefficient99/100 are
kept exact. Integer orientation facts use ordinary kernel decide. These
bridges do not yet classify a full physical slice or assert a shell. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 def iPhysicalHeightCode (j : Fin 49) : Fin 3 := unitPermInvFun iCoreVertices j 2

 def iReferenceVerticalCoordinate (j : Fin 49) (q : UnitSpace) : ℝ :=
    if unitNeg iCoreVertices j (iPhysicalHeightCode j) then -q (iPhysicalHeightCode j)
    else q (iPhysicalHeightCode j)

 def iReferenceStripPoint (j : Fin 49) (q : UnitSpace) : UnitSpace :=
    if UnitStraight iCoreVertices j then quarterInput (iChildTwist j) (stripToSource j q)
    else lBend (quarterInput (iChildTwist j) (stripToSource j q))

 def iChildSectionLevel (δ : ℝ) (j : Fin 49) (z : ℝ) : ℝ :=
    49*z/δ-49*(1-δ)*(corePoint (unitPoint iCoreVertices j 0) 2)/δ-7*(j.val : ℝ)

 theorem source_i_positive_reference_vertical :
    ∀j : Fin 49,iPhysicalHeightCode j≠0 →
      unitNeg iCoreVertices j (iPhysicalHeightCode j)=false := by decide

 theorem iChildMap_vertical_coordinate (j : Fin 49) (q : UnitSpace) :
    iChildMap j q 2=corePoint (unitPoint iCoreVertices j 0) 2+iReferenceVerticalCoordinate j q/7 := by
  have hp : iUnitPermutation j (iPhysicalHeightCode j)=2 := (source_axis_inverses.1 j 2).2
  have h := iChildMap_apply_permutation j q (iPhysicalHeightCode j)
  rw [hp] at h
  exact h.trans (by unfold iReferenceVerticalCoordinate;ring)

 theorem iReferenceVerticalCoordinate_zero (j : Fin 49) (q : UnitSpace) (h : iPhysicalHeightCode j=0) :
    iReferenceVerticalCoordinate j q=if unitNeg iCoreVertices j 0 then -q 0 else q 0 := by
  simp only [iReferenceVerticalCoordinate,h]

 theorem iReferenceVerticalCoordinate_one (j : Fin 49) (q : UnitSpace) (h : iPhysicalHeightCode j=1) :
    iReferenceVerticalCoordinate j q=q 1 := by
  have hn := source_i_positive_reference_vertical j (by rw [h];decide)
  unfold iReferenceVerticalCoordinate
  rw [hn]
  simp only [Bool.false_eq_true,ite_false,h]

 theorem iReferenceVerticalCoordinate_two (j : Fin 49) (q : UnitSpace) (h : iPhysicalHeightCode j=2) :
    iReferenceVerticalCoordinate j q=q 2 := by
  have hn := source_i_positive_reference_vertical j (by rw [h];decide)
  unfold iReferenceVerticalCoordinate
  rw [hn]
  simp only [Bool.false_eq_true,ite_false,h]

 theorem iChildSectionLevel_iff {δ : ℝ} (hδ : δ≠0) (j : Fin 49) (v t z : ℝ) :
    (1-δ)*(corePoint (unitPoint iCoreVertices j 0) 2+v/7)+δ*((j.val : ℝ)+t/7)/7=z ↔
      t+(7*(1-δ)/δ)*v=iChildSectionLevel δ j z := by
  have hident : (δ/49)*(t+(7*(1-δ)/δ)*v-iChildSectionLevel δ j z)=
      (1-δ)*(corePoint (unitPoint iCoreVertices j 0) 2+v/7)+δ*((j.val : ℝ)+t/7)/7-z := by
    unfold iChildSectionLevel
    field_simp [hδ] <;> ring
  have hc : δ/49≠0 := div_ne_zero hδ (by norm_num)
  constructor
  · intro h
    have hz : (δ/49)*(t+(7*(1-δ)/δ)*v-iChildSectionLevel δ j z)=0 := by
      rw [hident,h,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)
  · intro h
    have hz : (1-δ)*(corePoint (unitPoint iCoreVertices j 0) 2+v/7)+δ*((j.val : ℝ)+t/7)/7-z=0 := by
      rw [←hident,h,sub_self,mul_zero]
    exact sub_eq_zero.mp hz

 theorem iOriginalHeightHomeomorph_strip_height {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) :
    iOriginalHeightHomeomorph hδ0 hδ1 (iStripMap j q) 2=
      (1-δ)*iStripMap j q 2+δ*q 2/7 := by
  let p : parameterCylinder := ⟨q,parameterStrip_subset_cylinder j hq⟩
  have he : (iClosedStripSystem.gluedHomeomorph p : UnitSpace)=iStripMap j q :=
    iClosedStripSystem_glued_apply j p hq
  have h := iMixedParameterHeight_formula hδ0 hδ1 p
  change iOriginalHeightHomeomorph hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph p) 2=
    (1-δ)*(iClosedStripSystem.gluedHomeomorph p : UnitSpace) 2+δ*q 2/7 at h
  rw [he] at h
  exact h

 theorem iOriginalHeightHomeomorph_strip_level_iff {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) (z : ℝ) :
    iOriginalHeightHomeomorph hδ0.le hδ1 (iStripMap j q) 2=z ↔
      stripToSource j q 2+(7*(1-δ)/δ)*iReferenceVerticalCoordinate j (iReferenceStripPoint j q)=
        iChildSectionLevel δ j z := by
  rw [iOriginalHeightHomeomorph_strip_height hδ0.le hδ1 j hq]
  change (1-δ)*iChildMap j (iReferenceStripPoint j q) 2+δ*q 2/7=z ↔ _
  rw [iChildMap_vertical_coordinate]
  have he : (j.val : ℝ)+(stripToSource j q 2)/7=q 2 := by
    change (j.val : ℝ)+(7*(q 2-(j.val : ℝ)))/7=q 2
    ring
  have h := iChildSectionLevel_iff hδ0.ne' j (iReferenceVerticalCoordinate j (iReferenceStripPoint j q))
    (stripToSource j q 2) z
  rw [he] at h
  exact h

 theorem iOriginalMix_reference_coefficient :
    7*(1-(99/100 : ℝ))/(99/100)=7/99 ∧ (0 : ℝ)<7/99 ∧ (7/99 : ℝ)≤1/4 := by norm_num

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_positive_reference_vertical
#print axioms RicciVerification.Grushin.Wu.iChildMap_vertical_coordinate
#print axioms RicciVerification.Grushin.Wu.iReferenceVerticalCoordinate_zero
#print axioms RicciVerification.Grushin.Wu.iReferenceVerticalCoordinate_one
#print axioms RicciVerification.Grushin.Wu.iReferenceVerticalCoordinate_two
#print axioms RicciVerification.Grushin.Wu.iChildSectionLevel_iff
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_strip_height
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_strip_level_iff
#print axioms RicciVerification.Grushin.Wu.iOriginalMix_reference_coefficient
