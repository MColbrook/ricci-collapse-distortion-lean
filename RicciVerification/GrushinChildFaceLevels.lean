module

public import RicciVerification.GrushinSingleChildSlices

/-! Exact actual child face heights and normalized level margins. Integer
certificates retain every original child type and vertical frame code.
The reference vertical span is0,7/2 or7; actual Euclidean scaling is1/7.
Ordinary kernel decide and exact field algebra are used throughout. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 def iChildReferenceVerticalSpan (j : Fin 49) : ℝ :=
    if UnitStraight iCoreVertices j then (if iPhysicalHeightCode j=2 then 7 else 0)
    else (if iPhysicalHeightCode j=0 then 0 else 7/2)

 def iChildSectionTopLevel (j : Fin 49) : ℝ := 7+(7/99)*iChildReferenceVerticalSpan j

 theorem source_i_child_face_points : ∀j : Fin 49,
    iIntegerFacePoint (iChildEntryFace j)=unitPoint iCoreVertices j 0 ∧
    iIntegerFacePoint (iChildExitFace j)=unitPoint iCoreVertices j 2 := by decide

 theorem source_i_child_vertical_span : ∀j : Fin 49,
    gridCoord (unitPoint iCoreVertices j 2) 2-gridCoord (unitPoint iCoreVertices j 0) 2=
      if UnitStraight iCoreVertices j then (if iPhysicalHeightCode j=2 then 2 else 0)
      else (if iPhysicalHeightCode j=0 then 0 else 1) := by decide

 theorem source_i_straight_height_code : ∀j : Fin 49,UnitStraight iCoreVertices j →
    iPhysicalHeightCode j=1 ∨ iPhysicalHeightCode j=2 := by decide

 theorem source_i_child_vertical_face_codes : ∀j : Fin 49,
    (gridCoord (iIntegerFaceTangent (iChildEntryFace j)) 2=1 ↔ iPhysicalHeightCode j=2) ∧
    (gridCoord (iIntegerFaceTangent (iChildExitFace j)) 2=1 ↔
      if UnitStraight iCoreVertices j then iPhysicalHeightCode j=2 else iPhysicalHeightCode j=1) := by decide

 theorem iIntegerFaceHeight_formula {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (k : Fin 50) :
    iIntegerFaceHeight hδ0 hδ1 k=(1-δ)*corePoint (iIntegerFacePoint k) 2+δ*(k.val : ℝ)/7 := by
  unfold iIntegerFaceHeight
  rw [iMixedParameterHeight_formula,
    iOriginalCore_integer_face (integerZeroParameter k) k rfl]
  change (1-δ)*iIntegerFaceMap k 0 0 2+δ*(k.val : ℝ)/7=_
  rw [iIntegerFaceMap_coordinate]
  ring

 theorem iChildReferenceVerticalSpan_physical (j : Fin 49) :
    corePoint (unitPoint iCoreVertices j 2) 2-corePoint (unitPoint iCoreVertices j 0) 2=
      iChildReferenceVerticalSpan j/7 := by
  have h : (gridCoord (unitPoint iCoreVertices j 2) 2 : ℝ)-
      (gridCoord (unitPoint iCoreVertices j 0) 2 : ℝ)=
      if UnitStraight iCoreVertices j then (if iPhysicalHeightCode j=2 then 2 else 0)
      else (if iPhysicalHeightCode j=0 then 0 else 1) := by
    exact_mod_cast source_i_child_vertical_span j
  change (gridCoord (unitPoint iCoreVertices j 2) 2 : ℝ)/2-
    (gridCoord (unitPoint iCoreVertices j 0) 2 : ℝ)/2=_
  unfold iChildReferenceVerticalSpan
  split_ifs at h ⊢ <;> linarith only [h]

 theorem iChildSectionLevel_entry_offset {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (j : Fin 49) (z : ℝ) :
    iChildSectionLevel δ j z=49*(z-iIntegerFaceHeight hδ0.le hδ1 (iChildEntryFace j))/δ := by
  rw [iIntegerFaceHeight_formula,(source_i_child_face_points j).1]
  change iChildSectionLevel δ j z=49*(z-((1-δ)*corePoint (unitPoint iCoreVertices j 0) 2+δ*(j.val : ℝ)/7))/δ
  unfold iChildSectionLevel
  field_simp [hδ0.ne'] <;> ring

 theorem iChildSectionLevel_exit_offset {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (j : Fin 49) (z : ℝ) :
    iChildSectionLevel δ j z=7+(7*(1-δ)/δ)*iChildReferenceVerticalSpan j+
      49*(z-iIntegerFaceHeight hδ0.le hδ1 (iChildExitFace j))/δ := by
  have hs : iChildReferenceVerticalSpan j=
      7*(corePoint (unitPoint iCoreVertices j 2) 2-corePoint (unitPoint iCoreVertices j 0) 2) := by
    linarith only [iChildReferenceVerticalSpan_physical j]
  rw [iIntegerFaceHeight_formula,(source_i_child_face_points j).2,hs]
  simp only [iChildExitFace,Nat.cast_add,Nat.cast_one]
  unfold iChildSectionLevel
  field_simp [hδ0.ne'] <;> ring

 theorem iChildSectionLevel_between_face_bands_99 (j : Fin 49) {r z : ℝ}
    (hlow : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)+r/700≤z)
    (hhigh : z≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-r/700) :
    (7/99)*r≤ iChildSectionLevel (99/100) j z ∧
      iChildSectionLevel (99/100) j z≤ iChildSectionTopLevel j-(7/99)*r := by
  constructor
  · rw [iChildSectionLevel_entry_offset (δ:=99/100) (by norm_num) (by norm_num)]
    nlinarith only [hlow]
  · rw [iChildSectionLevel_exit_offset (δ:=99/100) (by norm_num) (by norm_num)]
    unfold iChildSectionTopLevel
    nlinarith only [hhigh]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_child_face_points
#print axioms RicciVerification.Grushin.Wu.source_i_child_vertical_span
#print axioms RicciVerification.Grushin.Wu.source_i_straight_height_code
#print axioms RicciVerification.Grushin.Wu.source_i_child_vertical_face_codes
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_formula
#print axioms RicciVerification.Grushin.Wu.iChildReferenceVerticalSpan_physical
#print axioms RicciVerification.Grushin.Wu.iChildSectionLevel_entry_offset
#print axioms RicciVerification.Grushin.Wu.iChildSectionLevel_exit_offset
#print axioms RicciVerification.Grushin.Wu.iChildSectionLevel_between_face_bands_99
