module

public import RicciVerification.GrushinStripPieces

/-! Recognition of actual terminal child faces by the genuine strip maps.
The finite integer boxes are linked to their actual Euclidean similarity
images. No inverse compatibility or core-union homeomorphism is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def iExitSourceBox : IntegerBox := ⟨![-6,-6,14],![6,6,14]⟩
def lExitSourceBox : IntegerBox := ⟨![-6,7,1],![6,7,13]⟩

/-- The actual source exit square becomes the complete actual terminal face. -/
theorem source_exit_face_boxes :
    (∀(j : Fin 49)(r : Fin 3),
      (transformedSourceBox (unitPoint iCoreVertices j 0) (iUnitPermutation j)
        (unitNeg iCoreVertices j) (if UnitStraight iCoreVertices j then iExitSourceBox else lExitSourceBox)).lower r=
        (unitFaceBox iCoreVertices j).lower r ∧
      (transformedSourceBox (unitPoint iCoreVertices j 0) (iUnitPermutation j)
        (unitNeg iCoreVertices j) (if UnitStraight iCoreVertices j then iExitSourceBox else lExitSourceBox)).upper r=
        (unitFaceBox iCoreVertices j).upper r) ∧
    (∀(j : Fin 49)(r : Fin 3),
      (transformedSourceBox (unitPoint lCoreVertices j 0) (lUnitPermutation j)
        (unitNeg lCoreVertices j) (if UnitStraight lCoreVertices j then iExitSourceBox else lExitSourceBox)).lower r=
        (unitFaceBox lCoreVertices j).lower r ∧
      (transformedSourceBox (unitPoint lCoreVertices j 0) (lUnitPermutation j)
        (unitNeg lCoreVertices j) (if UnitStraight lCoreVertices j then iExitSourceBox else lExitSourceBox)).upper r=
        (unitFaceBox lCoreVertices j).upper r) := by decide

theorem lBend_exit_normal {q : UnitSpace} (hq : q∈iBlock)
    (he : lBend q 1=7/2) : q 2=7 := by
  change bendY (q 1) (q 2)=7/2 at he
  by_cases hs : q 2≤7/2
  · rw [bendY,max_eq_right (by linarith : q 2-7/2≤0)] at he
    linarith [hq.2.1.2]
  · rw [bendY,max_eq_left (by linarith : 0≤q 2-7/2)] at he
    have hp : (7-q 2)*(7/2-q 1)=0 := by nlinarith [he]
    rcases mul_eq_zero.mp hp with hp | hp
    · linarith
    · linarith [hq.2.1.2]

theorem mem_exitSourceBox_normal {straight : Prop} [Decidable straight] {q : UnitSpace}
    (hq : q∈iBlock)
    (he : (if straight then q else lBend q)∈
      scaledIntegerBox 2 (if straight then iExitSourceBox else lExitSourceBox)) : q 2=7 := by
  by_cases h : straight
  · simp only [h,ite_true] at he
    have hh := he 2
    norm_num [iExitSourceBox] at hh
    linarith
  · simp only [h,ite_false] at he
    have hh := he 1
    norm_num [lExitSourceBox] at hh
    exact lBend_exit_normal hq (by linarith)

theorem iChildMap_exit_face_image (j : Fin 49) :
    iChildMap j '' scaledIntegerBox 2
      (if UnitStraight iCoreVertices j then iExitSourceBox else lExitSourceBox)=
      scaledIntegerBox 14 (unitFaceBox iCoreVertices j) := by
  change unitSimilarity _ _ '' _=_
  rw [unitSimilarity_image_box]
  ext q
  simp only [scaledIntegerBox,Set.mem_setOf_eq]
  simp_rw [(source_exit_face_boxes.1 j _).1,(source_exit_face_boxes.1 j _).2]

/-- Actual membership in a physical child exit face forces the source seam. -/
theorem iStripMap_exit_face (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j)
    (he : iStripMap j q∈scaledIntegerBox 14 (unitFaceBox iCoreVertices j)) :
    q 2=(j.val : ℝ)+1 := by
  rw [←iChildMap_exit_face_image] at he
  obtain ⟨z,hz,hzq⟩ := he
  have hzq' : z=(if UnitStraight iCoreVertices j then
      quarterInput (iChildTwist j) (stripToSource j q)
      else lBend (quarterInput (iChildTwist j) (stripToSource j q))) := by
    apply (iSimilarityHomeomorph j).injective
    exact hzq
  rw [hzq'] at hz
  have hsource : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hn := mem_exitSourceBox_normal hsource hz
  change 7*(q 2-(j.val : ℝ))=7 at hn
  linarith

theorem lChildMap_exit_face_image (j : Fin 49) :
    lChildMap j '' scaledIntegerBox 2
      (if UnitStraight lCoreVertices j then iExitSourceBox else lExitSourceBox)=
      scaledIntegerBox 14 (unitFaceBox lCoreVertices j) := by
  change unitSimilarity _ _ '' _=_
  rw [unitSimilarity_image_box]
  ext q
  simp only [scaledIntegerBox,Set.mem_setOf_eq]
  simp_rw [(source_exit_face_boxes.2 j _).1,(source_exit_face_boxes.2 j _).2]

/-- Actual membership in a physical child exit face forces the source seam. -/
theorem lStripMap_exit_face (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j)
    (he : lStripMap j q∈scaledIntegerBox 14 (unitFaceBox lCoreVertices j)) :
    q 2=(j.val : ℝ)+1 := by
  rw [←lChildMap_exit_face_image] at he
  obtain ⟨z,hz,hzq⟩ := he
  have hzq' : z=(if UnitStraight lCoreVertices j then
      quarterInput (lChildTwist j) (stripToSource j q)
      else lBend (quarterInput (lChildTwist j) (stripToSource j q))) := by
    apply (lSimilarityHomeomorph j).injective
    exact hzq
  rw [hzq'] at hz
  have hsource : quarterInput (lChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hn := mem_exitSourceBox_normal hsource hz
  change 7*(q 2-(j.val : ℝ))=7 at hn
  linarith

end RicciVerification.Grushin.Wu
end
