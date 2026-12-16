module

public import RicciVerification.GrushinPLHeightMonotone
public import RicciVerification.GrushinStripLipschitz

/-! Actual closed I-child strip maps using the new affine-branch bend.
The ambient formula clamps only transverse coordinates outside the parameter
cylinder; it changes no point in an actual strip. This gives whole-plane
seam identities for the general closed-strip gluing interface. The actual
physical unit similarities, original twists and complete endfaces are retained.
No whole-tube, enlarged collar, framed shell or infinite embedding is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def stripTransverseClamp (q : UnitSpace) : UnitSpace :=
  stripPoint (max (-3/7) (min (q 0) (3/7))) (max (-3/7) (min (q 1) (3/7))) (q 2)

 theorem stripTransverseClamp_bounds (q : UnitSpace) :
    stripTransverseClamp q 0∈Icc (-3/7 : ℝ) (3/7) ∧
      stripTransverseClamp q 1∈Icc (-3/7 : ℝ) (3/7) := by
  constructor <;> exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

@[simp] theorem stripTransverseClamp_height (q : UnitSpace) : stripTransverseClamp q 2=q 2 := rfl

 theorem stripTransverseClamp_eq {q : UnitSpace}
    (h0 : q 0∈Icc (-3/7 : ℝ) (3/7)) (h1 : q 1∈Icc (-3/7 : ℝ) (3/7)) :
    stripTransverseClamp q=q := by
  ext j
  fin_cases j
  · change max (-3/7) (min (q 0) (3/7))=q 0
    rw [min_eq_left h0.2,max_eq_right h0.1]
  · change max (-3/7) (min (q 1) (3/7))=q 1
    rw [min_eq_left h1.2,max_eq_right h1.1]
  · rfl

 theorem continuous_stripTransverseClamp : Continuous stripTransverseClamp := by
  unfold stripTransverseClamp stripPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp <;> fun_prop

/-- The actual new I strip formula; clamping is inert on the whole closed strip. -/
def iPLStripMap (j : Fin 49) (q : UnitSpace) : UnitSpace :=
  iChildMap j (if UnitStraight iCoreVertices j then
    quarterInput (iChildTwist j) (stripToSource j (stripTransverseClamp q)) else
    plLBend (quarterInput (iChildTwist j) (stripToSource j (stripTransverseClamp q))))

 theorem continuous_iPLStripMap (j : Fin 49) : Continuous (iPLStripMap j) := by
  have hc : Continuous (iChildMap j) := (iSimilarityHomeomorph j).continuous
  have hs := (continuous_quarterInput (iChildTwist j)).comp
    ((continuous_stripToSource j).comp continuous_stripTransverseClamp)
  unfold iPLStripMap
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
    exact hc.comp hs
  · simp only [if_neg h]
    exact hc.comp (continuous_plLBend.comp hs)

 theorem iPLStripMap_formula (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) :
    iPLStripMap j q=iChildMap j (if UnitStraight iCoreVertices j then
      quarterInput (iChildTwist j) (stripToSource j q) else
      plLBend (quarterInput (iChildTwist j) (stripToSource j q))) := by
  unfold iPLStripMap
  rw [stripTransverseClamp_eq hq.1 hq.2.1]

/-- Equality on each complete endface, including the clamped ambient extension. -/
theorem iPLStripMap_endface (j : Fin 49) (q : UnitSpace)
    (ht : q 2=(j.val : ℝ) ∨ q 2=(j.val : ℝ)+1) :
    iPLStripMap j q=iStripMap j (stripTransverseClamp q) := by
  have hxy := stripTransverseClamp_bounds q
  have hq : stripTransverseClamp q∈parameterStrip j := by
    refine ⟨hxy.1,hxy.2,?_,?_⟩
    · change (j.val : ℝ)≤q 2
      rcases ht with ht | ht <;> linarith
    · change q 2≤(j.val : ℝ)+1
      rcases ht with ht | ht <;> linarith
  have hsrc : quarterInput (iChildTwist j) (stripToSource j (stripTransverseClamp q))∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j _).mp hq)
  unfold iPLStripMap iStripMap
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
  · simp only [if_neg h]
    congr 1
    apply plLBend_endface_eq_lBend hsrc
    change 7*(q 2-(j.val : ℝ))=0 ∨ 7*(q 2-(j.val : ℝ))=7
    rcases ht with ht | ht
    · left
      rw [ht]
      ring
    · right
      rw [ht]
      ring

/-- The actual new maps agree on EVERY whole seam plane. -/
theorem iPLStripMap_whole_seam (j : Fin 48) (q : UnitSpace) (ht : q 2=(j.val : ℝ)+1) :
    iPLStripMap j.castSucc q=iPLStripMap j.succ q := by
  have hsucc : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [iPLStripMap_endface j.castSucc q (Or.inr (by simpa only [Fin.val_castSucc] using ht)),
    iPLStripMap_endface j.succ q (Or.inl (ht.trans hsucc.symm))]
  have he : stripTransverseClamp q=stripPoint (stripTransverseClamp q 0) (stripTransverseClamp q 1) ((j.val : ℝ)+1) :=
    eq_stripPoint_of_third _ _ ht
  rw [he]
  exact iStripMap_whole_seam j _ _

private theorem quarterInput_transverse_eq (k : Fin 4) {q r : UnitSpace}
    (h0 : q 0=r 0) (h1 : q 1=r 1) :
    quarterInput k q 0=quarterInput k r 0 ∧ quarterInput k q 1=quarterInput k r 1 := by
  fin_cases k <;> simp only [quarterInput,quarterX,quarterY,Fin.isValue] <;> simp_all

/-- For every fixed transverse input the genuine physical I-strip height is
nondecreasing. This is proved for the actual source directions and new formula. -/
theorem iPLStripMap_height_mono (j : Fin 49) {q r : UnitSpace}
    (h0 : q 0=r 0) (h1 : q 1=r 1) (h2 : q 2≤r 2) :
    iPLStripMap j q 2≤ iPLStripMap j r 2 := by
  let p := quarterInput (iChildTwist j) (stripToSource j (stripTransverseClamp q))
  let p' := quarterInput (iChildTwist j) (stripToSource j (stripTransverseClamp r))
  have he0 : stripToSource j (stripTransverseClamp q) 0=stripToSource j (stripTransverseClamp r) 0 := by
    change 7*max (-3/7) (min (q 0) (3/7))=7*max (-3/7) (min (r 0) (3/7))
    rw [h0]
  have he1 : stripToSource j (stripTransverseClamp q) 1=stripToSource j (stripTransverseClamp r) 1 := by
    change 7*max (-3/7) (min (q 1) (3/7))=7*max (-3/7) (min (r 1) (3/7))
    rw [h1]
  have hp := quarterInput_transverse_eq (iChildTwist j) he0 he1
  have hp2 : p 2≤p' 2 := by
    change 7*(q 2-(j.val : ℝ))≤7*(r 2-(j.val : ℝ))
    linarith
  change iChildMap j (if UnitStraight iCoreVertices j then p else plLBend p) 2≤
    iChildMap j (if UnitStraight iCoreVertices j then p' else plLBend p') 2
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
    exact iChildMap_straight_height_mono j hp.1 hp.2 hp2
  · simp only [if_neg h]
    have hb := plLBend_height_coordinates_mono hp.2 hp2
    exact iChildMap_bent_height_mono j h hp.1 hb.1 hb.2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.stripTransverseClamp_bounds
#print axioms RicciVerification.Grushin.Wu.stripTransverseClamp_height
#print axioms RicciVerification.Grushin.Wu.stripTransverseClamp_eq
#print axioms RicciVerification.Grushin.Wu.continuous_stripTransverseClamp
#print axioms RicciVerification.Grushin.Wu.continuous_iPLStripMap
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_formula
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_endface
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_whole_seam
#print axioms RicciVerification.Grushin.Wu.iPLStripMap_height_mono
