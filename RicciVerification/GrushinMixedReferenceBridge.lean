module

public import RicciVerification.GrushinMixedChildCoordinates

/-! A genuine inverse reference-to-parameter coordinate map pays membership
and all source preimages before normalizing the actual deformed child.
The original twist, similarity and bend are retained. The vertical-Y,
vertical-Z and signed unused-coordinate scalar models are then EXACT
physical-height equations. Full moving-slice/interface classification and
kernel transport remain separate. Canonical homeomorphism cancellation
and exact real algebra reuse Mathlib, Apache2. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iReferenceToParameter (j : Fin 49) (q : UnitSpace) : UnitSpace :=
    (stripCoordinateHomeomorph j).symm ((quarterHomeomorph (iChildTwist j)).symm q)

 def iReferenceChildMap (j : Fin 49) (q : UnitSpace) : UnitSpace :=
    iChildMap j (if UnitStraight iCoreVertices j then q else lBend q)

 theorem iReferenceToParameter_quarter (j : Fin 49) (q : UnitSpace) :
    quarterInput (iChildTwist j) (stripToSource j (iReferenceToParameter j q))=q := by
  change (quarterHomeomorph (iChildTwist j))
    ((stripCoordinateHomeomorph j) ((stripCoordinateHomeomorph j).symm
      ((quarterHomeomorph (iChildTwist j)).symm q)))=q
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

 theorem iReferenceToParameter_source_height (j : Fin 49) (q : UnitSpace) :
    stripToSource j (iReferenceToParameter j q) 2=q 2 := by
  have h := congrArg (fun x : UnitSpace => x 2) (iReferenceToParameter_quarter j q)
  change stripToSource j (iReferenceToParameter j q) 2=q 2 at h
  exact h

 theorem iReferenceToParameter_mem (j : Fin 49) {q : UnitSpace} (hq : q∈iBlock) :
    iReferenceToParameter j q∈parameterStrip j := by
  apply (mem_parameterStrip_iff j _).mpr
  apply (quarterInput_mem_iBlock_iff (iChildTwist j) _).mpr
  rw [iReferenceToParameter_quarter]
  exact hq

 theorem iStripMap_referenceToParameter (j : Fin 49) (q : UnitSpace) :
    iStripMap j (iReferenceToParameter j q)=iReferenceChildMap j q := by
  unfold iStripMap iReferenceChildMap
  rw [iReferenceToParameter_quarter]

 theorem iReferenceToParameter_height (j : Fin 49) (q : UnitSpace) :
    iReferenceToParameter j q 2=(j.val : ℝ)+q 2/7 := by
  have h := iReferenceToParameter_source_height j q
  change 7*(iReferenceToParameter j q 2-(j.val : ℝ))=q 2 at h
  linarith

 theorem iOriginalHeightHomeomorph_reference_height {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (j : Fin 49) {q : UnitSpace} (hq : q∈iBlock) :
    iOriginalHeightHomeomorph hδ0 hδ1 (iReferenceChildMap j q) 2=
      (1-δ)*iReferenceChildMap j q 2+δ*((j.val : ℝ)+q 2/7)/7 := by
  have h := iOriginalHeightHomeomorph_strip_height hδ0 hδ1 j (iReferenceToParameter_mem j hq)
  rw [iStripMap_referenceToParameter,iReferenceToParameter_height] at h
  exact h

 theorem iOriginalHeightHomeomorph_reference_level_iff {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (j : Fin 49) {q : UnitSpace} (hq : q∈iBlock) (z : ℝ) :
    iOriginalHeightHomeomorph hδ0.le hδ1 (iReferenceChildMap j q) 2=z ↔
      q 2+(7*(1-δ)/δ)*iReferenceVerticalCoordinate j
        (if UnitStraight iCoreVertices j then q else lBend q)=iChildSectionLevel δ j z := by
  rw [iOriginalHeightHomeomorph_reference_height hδ0.le hδ1 j hq]
  change (1-δ)*iChildMap j (if UnitStraight iCoreVertices j then q else lBend q) 2+
    δ*((j.val : ℝ)+q 2/7)/7=z ↔ _
  rw [iChildMap_vertical_coordinate]
  exact iChildSectionLevel_iff hδ0.ne' j _ _ z

 theorem iOriginalHeightHomeomorph_bent_verticalY_level_iff {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1)
    {q : UnitSpace} (hq : q∈iBlock) (z : ℝ) :
    iOriginalHeightHomeomorph hδ0.le hδ1 (iChildMap j (lBend q)) 2=z ↔
      q 2+(7*(1-δ)/δ)*bendY (q 1) (q 2)=iChildSectionLevel δ j z := by
  have h := iOriginalHeightHomeomorph_reference_level_iff hδ0 hδ1 j hq z
  simp only [iReferenceChildMap,ite_eq_right hj,iReferenceVerticalCoordinate_one j (lBend q) hc] at h
  exact h

 theorem iOriginalHeightHomeomorph_bent_verticalZ_level_iff {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2)
    {q : UnitSpace} (hq : q∈iBlock) (z : ℝ) :
    iOriginalHeightHomeomorph hδ0.le hδ1 (iChildMap j (lBend q)) 2=z ↔
      q 2+(7*(1-δ)/δ)*bendZ (q 1) (q 2)=iChildSectionLevel δ j z := by
  have h := iOriginalHeightHomeomorph_reference_level_iff hδ0 hδ1 j hq z
  simp only [iReferenceChildMap,ite_eq_right hj,iReferenceVerticalCoordinate_two j (lBend q) hc] at h
  exact h

 theorem iOriginalHeightHomeomorph_bent_verticalX_level_iff {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=0)
    {q : UnitSpace} (hq : q∈iBlock) (z : ℝ) :
    iOriginalHeightHomeomorph hδ0.le hδ1 (iChildMap j (lBend q)) 2=z ↔
      q 2+(7*(1-δ)/δ)*(if unitNeg iCoreVertices j 0 then -q 0 else q 0)=iChildSectionLevel δ j z := by
  have h := iOriginalHeightHomeomorph_reference_level_iff hδ0 hδ1 j hq z
  simp only [iReferenceChildMap,ite_eq_right hj,iReferenceVerticalCoordinate_zero j (lBend q) hc] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_quarter
#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_source_height
#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_mem
#print axioms RicciVerification.Grushin.Wu.iStripMap_referenceToParameter
#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_height
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_reference_height
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_reference_level_iff
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_bent_verticalY_level_iff
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_bent_verticalZ_level_iff
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_bent_verticalX_level_iff
