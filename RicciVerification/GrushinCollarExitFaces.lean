module

public import RicciVerification.GrushinCollarPieces

/-! Recognition of exact terminal faces for the actual widened physical tube.
Every finite transformed face is linked to the genuine similarity image,
and every preimage is forced to the actual shared parameter end face. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def iCollarExitSourceBox : IntegerBox := ⟨![-25,-25,56],![25,25,56]⟩
def lCollarExitSourceBox : IntegerBox := ⟨![-25,28,3],![25,28,53]⟩

/-- The actual source exit square becomes the complete actual terminal face. -/
theorem collar_exit_face_boxes :
    (∀(j : Fin 49)(r : Fin 3),
      (transformedCollarBox (unitPoint iCoreVertices j 0) (iUnitPermutation j)
        (unitNeg iCoreVertices j) (if UnitStraight iCoreVertices j then iCollarExitSourceBox else lCollarExitSourceBox)).lower r=
        (collarFaceBox iCoreVertices j).lower r ∧
      (transformedCollarBox (unitPoint iCoreVertices j 0) (iUnitPermutation j)
        (unitNeg iCoreVertices j) (if UnitStraight iCoreVertices j then iCollarExitSourceBox else lCollarExitSourceBox)).upper r=
        (collarFaceBox iCoreVertices j).upper r) ∧
    (∀(j : Fin 49)(r : Fin 3),
      (transformedCollarBox (unitPoint lCoreVertices j 0) (lUnitPermutation j)
        (unitNeg lCoreVertices j) (if UnitStraight lCoreVertices j then iCollarExitSourceBox else lCollarExitSourceBox)).lower r=
        (collarFaceBox lCoreVertices j).lower r ∧
      (transformedCollarBox (unitPoint lCoreVertices j 0) (lUnitPermutation j)
        (unitNeg lCoreVertices j) (if UnitStraight lCoreVertices j then iCollarExitSourceBox else lCollarExitSourceBox)).upper r=
        (collarFaceBox lCoreVertices j).upper r) := by decide

theorem lBend_collar_exit_normal {q : UnitSpace} (hq : q∈wideIBlock collarWidth)
    (he : lBend q 1=7/2) : q 2=7 := by
  change bendY (q 1) (q 2)=7/2 at he
  by_cases hs : q 2≤7/2
  · rw [bendY,max_eq_right (by linarith : q 2-7/2≤0)] at he
    have hb := hq.2.1.2
    norm_num [collarWidth] at hb
    linarith
  · rw [bendY,max_eq_left (by linarith : 0≤q 2-7/2)] at he
    have hp : (7-q 2)*(7/2-q 1)=0 := by nlinarith [he]
    rcases mul_eq_zero.mp hp with hp | hp
    · linarith
    · have hb := hq.2.1.2
      norm_num [collarWidth] at hb
      linarith

theorem mem_collarExitSourceBox_normal {straight : Prop} [Decidable straight] {q : UnitSpace}
    (hq : q∈wideIBlock collarWidth)
    (he : (if straight then q else lBend q)∈
      scaledIntegerBox 8 (if straight then iCollarExitSourceBox else lCollarExitSourceBox)) : q 2=7 := by
  by_cases h : straight
  · simp only [h,ite_true] at he
    have hh := he 2
    norm_num [iCollarExitSourceBox] at hh
    linarith
  · simp only [h,ite_false] at he
    have hh := he 1
    norm_num [lCollarExitSourceBox] at hh
    exact lBend_collar_exit_normal hq (by linarith)

theorem iChildMap_collar_exit_face_image (j : Fin 49) :
    iChildMap j '' scaledIntegerBox 8
      (if UnitStraight iCoreVertices j then iCollarExitSourceBox else lCollarExitSourceBox)=
      scaledIntegerBox 56 (collarFaceBox iCoreVertices j) := by
  change unitSimilarity _ _ '' _=_
  rw [unitSimilarity_image_collar_box]
  ext q
  simp only [scaledIntegerBox,Set.mem_setOf_eq]
  simp_rw [(collar_exit_face_boxes.1 j _).1,(collar_exit_face_boxes.1 j _).2]

/-- Actual membership in a physical child exit face forces the source seam. -/
theorem iCollarStripMap_exit_face (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j)
    (he : iCollarStripMap j q∈scaledIntegerBox 56 (collarFaceBox iCoreVertices j)) :
    q 2=(j.val : ℝ)+1 := by
  rw [←iChildMap_collar_exit_face_image] at he
  obtain ⟨z,hz,hzq⟩ := he
  have hzq' : z=(if UnitStraight iCoreVertices j then
      quarterInput (iChildTwist j) (stripToSource j (collarStretch q))
      else lBend (quarterInput (iChildTwist j) (stripToSource j (collarStretch q)))) := by
    apply (iSimilarityHomeomorph j).injective
    exact hzq
  rw [hzq'] at hz
  have hsource : quarterInput (iChildTwist j) (stripToSource j (collarStretch q))∈wideIBlock collarWidth := by
    rw [←collarStretch_stripToSource,←collarStretch_quarterInput]
    exact (collarStretch_mem_wideI_iff _).mp
      ((quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq))
  have hn := mem_collarExitSourceBox_normal hsource hz
  change 7*(q 2-(j.val : ℝ))=7 at hn
  linarith

theorem lChildMap_collar_exit_face_image (j : Fin 49) :
    lChildMap j '' scaledIntegerBox 8
      (if UnitStraight lCoreVertices j then iCollarExitSourceBox else lCollarExitSourceBox)=
      scaledIntegerBox 56 (collarFaceBox lCoreVertices j) := by
  change unitSimilarity _ _ '' _=_
  rw [unitSimilarity_image_collar_box]
  ext q
  simp only [scaledIntegerBox,Set.mem_setOf_eq]
  simp_rw [(collar_exit_face_boxes.2 j _).1,(collar_exit_face_boxes.2 j _).2]

/-- Actual membership in a physical child exit face forces the source seam. -/
theorem lCollarStripMap_exit_face (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j)
    (he : lCollarStripMap j q∈scaledIntegerBox 56 (collarFaceBox lCoreVertices j)) :
    q 2=(j.val : ℝ)+1 := by
  rw [←lChildMap_collar_exit_face_image] at he
  obtain ⟨z,hz,hzq⟩ := he
  have hzq' : z=(if UnitStraight lCoreVertices j then
      quarterInput (lChildTwist j) (stripToSource j (collarStretch q))
      else lBend (quarterInput (lChildTwist j) (stripToSource j (collarStretch q)))) := by
    apply (lSimilarityHomeomorph j).injective
    exact hzq
  rw [hzq'] at hz
  have hsource : quarterInput (lChildTwist j) (stripToSource j (collarStretch q))∈wideIBlock collarWidth := by
    rw [←collarStretch_stripToSource,←collarStretch_quarterInput]
    exact (collarStretch_mem_wideI_iff _).mp
      ((quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq))
  have hn := mem_collarExitSourceBox_normal hsource hz
  change 7*(q 2-(j.val : ℝ))=7 at hn
  linarith

end RicciVerification.Grushin.Wu
end
