module

public import RicciVerification.GrushinPLStripMaps
public import RicciVerification.GrushinPLBlockBounds

/-! Genuine closed-strip homeomorphisms for the new I reference.
Canonical subtype/composition homeomorphisms and the existing actual source
similarities are reused. Exact endfaces, source axis and physical exit-face
recognition are proved; no ambient tube extension or framing is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def plKindBlockHomeomorph (straight : Prop) [Decidable straight] :
    iBlock≃ₜ(↑(if straight then iBlock else lBlock : Set UnitSpace)) :=
  if h : straight then
    Homeomorph.setCongr (show iBlock=(if straight then iBlock else lBlock) by simp [h])
  else plLBlockHomeomorph.trans
    (Homeomorph.setCongr (show lBlock=(if straight then iBlock else lBlock) by simp [h]))

 theorem plKindBlockHomeomorph_apply (straight : Prop) [Decidable straight] (q : iBlock) :
    (plKindBlockHomeomorph straight q : UnitSpace)=
      if straight then (q : UnitSpace) else plLBend q := by
  by_cases h : straight <;> simp [plKindBlockHomeomorph,h,Homeomorph.setCongr]

 def iPLChildSourceHomeomorph (j : Fin 49) : iBlock≃ₜiChildBlock j :=
  (plKindBlockHomeomorph (UnitStraight iCoreVertices j)).trans
    ((iSimilarityHomeomorph j).image (if UnitStraight iCoreVertices j then iBlock else lBlock))

/-- Actual bijective map onto the complete physical child, including all boundary points. -/
def iPLStripPieceHomeomorph (j : Fin 49) : parameterStrip j≃ₜiChildBlock j :=
  ((stripSourceHomeomorph j).trans (quarterBlockHomeomorph (iChildTwist j))).trans
    (iPLChildSourceHomeomorph j)

 theorem iPLStripPieceHomeomorph_apply (j : Fin 49) (q : parameterStrip j) :
    (iPLStripPieceHomeomorph j q : UnitSpace)=iPLStripMap j q := by
  change iChildMap j (plKindBlockHomeomorph (UnitStraight iCoreVertices j)
    ((quarterBlockHomeomorph (iChildTwist j)) (stripSourceHomeomorph j q)) : UnitSpace)=_
  rw [plKindBlockHomeomorph_apply]
  exact (iPLStripMap_formula j q.property).symm

/-- Actual metric bounds on the whole closed strip, in genuine Euclidean distance. -/
theorem iPLStripMap_dist_bounds (j : Fin 49) {q q' : UnitSpace}
    (hq : q∈parameterStrip j) (hq' : q'∈parameterStrip j) :
    dist (iPLStripMap j q) (iPLStripMap j q')≤8*dist q q' ∧
      dist q q'≤16*dist (iPLStripMap j q) (iPLStripMap j q') := by
  have hsource : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hsource' : quarterInput (iChildTwist j) (stripToSource j q')∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q').mp hq')
  have hd : dist (quarterInput (iChildTwist j) (stripToSource j q))
      (quarterInput (iChildTwist j) (stripToSource j q'))=7*dist q q' := by
    rw [quarterInput_dist,stripToSource_dist]
  rw [iPLStripMap_formula j hq,iPLStripMap_formula j hq',iChildMap_dist]
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h,hd]
    constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q')]
  · simp only [if_neg h]
    have hf := plLBend_dist_le (quarterInput (iChildTwist j) (stripToSource j q))
      (quarterInput (iChildTwist j) (stripToSource j q'))
    have hb := plLUnbend_dist_le (plLBend (quarterInput (iChildTwist j) (stripToSource j q)))
      (plLBend (quarterInput (iChildTwist j) (stripToSource j q')))
    rw [plLUnbend_plLBend hsource,plLUnbend_plLBend hsource'] at hb
    rw [hd] at hf hb
    constructor <;> linarith

 theorem plLBend_exit_normal {q : UnitSpace} (hq : q∈iBlock)
    (he : plLBend q 1=7/2) : q 2=7 := by
  change plBendY (q 1) (q 2)=7/2 at he
  by_cases hs : q 2≤7/2
  · have hy := (plBend_lower hs (u:=q 1)).1
    rw [hy] at he
    linarith [hq.2.1.2]
  · have hy := (plBend_upper hq.2.1.1 hq.2.1.2 (show (7/2 : ℝ)≤q 2 by linarith)).1
    have hw : plWarp (q 1) (7-q 2)=0 := by linarith
    have hsec := plWarp_height_secant (q 1) (s:=0) (t:=7-q 2) (by linarith [hq.2.2.2])
    rw [plWarp_nonpos (le_refl (0 : ℝ)),hw] at hsec
    linarith [hq.2.2.2]

 theorem mem_plExitSourceBox_normal {straight : Prop} [Decidable straight] {q : UnitSpace}
    (hq : q∈iBlock)
    (he : (if straight then q else plLBend q)∈
      scaledIntegerBox 2 (if straight then iExitSourceBox else lExitSourceBox)) : q 2=7 := by
  by_cases h : straight
  · simp only [h,ite_true] at he
    have hh := he 2
    norm_num [iExitSourceBox] at hh
    linarith
  · simp only [h,ite_false] at he
    have hh := he 1
    norm_num [lExitSourceBox] at hh
    exact plLBend_exit_normal hq (by linarith)

/-- Membership in the actual physical exit face forces the original parameter seam. -/
theorem iPLStripMap_exit_face (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j)
    (he : iPLStripMap j q∈scaledIntegerBox 14 (unitFaceBox iCoreVertices j)) :
    q 2=(j.val : ℝ)+1 := by
  rw [iPLStripMap_formula j hq,←iChildMap_exit_face_image j] at he
  obtain ⟨z,hz,hzq⟩ := he
  have hzq' : z=(if UnitStraight iCoreVertices j then
      quarterInput (iChildTwist j) (stripToSource j q)
      else plLBend (quarterInput (iChildTwist j) (stripToSource j q))) := by
    apply (iSimilarityHomeomorph j).injective
    exact hzq
  rw [hzq'] at hz
  have hsource : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hn := mem_plExitSourceBox_normal hsource hz
  change 7*(q 2-(j.val : ℝ))=7 at hn
  linarith

/-- Exact agreement with the old physical source axis, at every source parameter. -/
theorem iPLStripMap_axis_eq_old (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j)
    (h0 : q 0=0) (h1 : q 1=0) : iPLStripMap j q=iStripMap j q := by
  have hsource : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hy : quarterInput (iChildTwist j) (stripToSource j q) 1=0 := by
    change quarterY (iChildTwist j) (7*q 0) (7*q 1)=0
    rw [h0,h1,mul_zero]
    generalize iChildTwist j=k
    fin_cases k <;> norm_num [quarterY]
  rw [iPLStripMap_formula j hq]
  unfold iStripMap
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
  · simp only [if_neg h]
    rw [plLBend_axis_eq_lBend hsource hy]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plKindBlockHomeomorph
#print axioms RicciVerification.Grushin.Wu.plKindBlockHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iPLChildSourceHomeomorph
#print axioms RicciVerification.Grushin.Wu.iPLStripPieceHomeomorph
#print axioms RicciVerification.Grushin.Wu.iPLStripPieceHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_dist_bounds
#print axioms RicciVerification.Grushin.Wu.plLBend_exit_normal
#print axioms RicciVerification.Grushin.Wu.mem_plExitSourceBox_normal
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_exit_face
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_axis_eq_old
