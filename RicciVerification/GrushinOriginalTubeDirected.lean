module

public import RicciVerification.GrushinEntryCoordinates
public import RicciVerification.GrushinBilinearProgress
public import RicciVerification.GrushinOriginalTubeMargins

/-! Unconditional directed compatibility of the original complete I-tube data.
Entry and exit progress use actual oriented affine normal coordinates. No
projection onto a physical square face is required. All ordered child pairs
are covered, including same, adjacent, nonadjacent and shared-face points.
Exterior data and an ambient monotone extension remain separate obligations. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iStrip_entry_parameter_progress (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) :
    q 2-(j.val : ℝ)≤14*iEntryScalar j (iStripMap j q) := by
  have hsrc : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hsim (u : UnitSpace) : (iSimilarityHomeomorph j).symm (iChildMap j u)=u :=
    (iSimilarityHomeomorph j).symm_apply_apply u
  unfold iEntryScalar iStripMap
  simp only [hsim]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [if_pos hs]
    change q 2-(j.val : ℝ)≤14*(7*(q 2-(j.val : ℝ))/7)
    linarith [hq.2.2.1]
  · simp only [if_neg hs]
    have h := bendZ_entry_progress hsrc.2.1.2 hsrc.2.2.1 hsrc.2.2.2
    change 7*(q 2-(j.val : ℝ))≤14*bendZ
      (quarterInput (iChildTwist j) (stripToSource j q) 1)
      (quarterInput (iChildTwist j) (stripToSource j q) 2) at h
    change q 2-(j.val : ℝ)≤14*(bendZ
      (quarterInput (iChildTwist j) (stripToSource j q) 1)
      (quarterInput (iChildTwist j) (stripToSource j q) 2)/7)
    linarith

 theorem iStrip_exit_parameter_progress (j : Fin 48) {q : UnitSpace} (hq : q∈parameterStrip j.castSucc) :
    (j.val : ℝ)+1-q 2≤ -14*iEntryScalar j.succ (iStripMap j.castSucc q) := by
  have hsrc : quarterInput (iChildTwist j.castSucc) (stripToSource j.castSucc q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j.castSucc q).mp hq)
  unfold iStripMap
  rw [iEntryScalar_child_transition]
  by_cases hs : UnitStraight iCoreVertices j.castSucc
  · simp only [if_pos hs]
    change (j.val : ℝ)+1-q 2≤ -14*((7*(q 2-(j.val : ℝ))-7)/7)
    have hqZ := hq.2.2.2
    simp only [Fin.val_castSucc] at hqZ
    linarith
  · simp only [if_neg hs]
    have h := bendY_exit_progress hsrc.2.1.2 hsrc.2.2.1 hsrc.2.2.2
    change 7-7*(q 2-(j.val : ℝ))≤14*(7/2-bendY
      (quarterInput (iChildTwist j.castSucc) (stripToSource j.castSucc q) 1)
      (quarterInput (iChildTwist j.castSucc) (stripToSource j.castSucc q) 2)) at h
    change (j.val : ℝ)+1-q 2≤ -14*((bendY
      (quarterInput (iChildTwist j.castSucc) (stripToSource j.castSucc q) 1)
      (quarterInput (iChildTwist j.castSucc) (stripToSource j.castSucc q) 2)-7/2)/7)
    linarith

 theorem iOriginalTube_entry_progress (j : Fin 49) (q : iThickCore) (hq : (q : UnitSpace)∈iChildBlock j) :
    iOriginalTubeParameter q-(j.val : ℝ)≤14*iEntryScalar j q := by
  have hp := iClosedStripSystem.gluedHomeomorph_symm_mem j q hq
  have he := iClosedStripSystem.gluedHomeomorph_symm_evaluation j q hq
  change iStripMap j (iClosedStripSystem.gluedHomeomorph.symm q : UnitSpace)=(q : UnitSpace) at he
  have h := iStrip_entry_parameter_progress j hp
  rw [he] at h
  exact h

 theorem iOriginalTube_exit_progress (j : Fin 48) (q : iThickCore)
    (hq : (q : UnitSpace)∈iChildBlock j.castSucc) :
    (j.val : ℝ)+1-iOriginalTubeParameter q≤ -14*iEntryScalar j.succ q := by
  have hp := iClosedStripSystem.gluedHomeomorph_symm_mem j.castSucc q hq
  have he := iClosedStripSystem.gluedHomeomorph_symm_evaluation j.castSucc q hq
  change iStripMap j.castSucc (iClosedStripSystem.gluedHomeomorph.symm q : UnitSpace)=(q : UnitSpace) at he
  have h := iStrip_exit_parameter_progress j hp
  rw [he] at h
  exact h

/-- The difficult later-minus-earlier adjacent pair has normalized constant2. -/
theorem iOriginalHeight_directed_adjacent (j : Fin 48) (p q : iThickCore)
    (hp : (p : UnitSpace)∈iChildBlock j.castSucc) (hq : (q : UnitSpace)∈iChildBlock j.succ) :
    iOriginalHeight q-iOriginalHeight p≤2*directedHeightCost q p := by
  have hin := iOriginalTube_entry_progress j.succ q hq
  have hout := iOriginalTube_exit_progress j p hp
  have hd := iEntryScalar_directed j.succ q p
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at hin
  unfold iOriginalHeight
  linarith

/-- A single actual ordered-pair data constant covers the entire original
closed thick core. The finite source geometry and normal bounds are proved. -/
theorem iOriginalHeight_directed (q r : iThickCore) :
    iOriginalHeight q-iOriginalHeight r≤128*directedHeightCost q r := by
  obtain ⟨i,hqi⟩ := Set.mem_iUnion.1 q.property
  obtain ⟨j,hrj⟩ := Set.mem_iUnion.1 r.property
  have hc := directedHeightCost_nonneg (q : UnitSpace) (r : UnitSpace)
  by_cases hij : i=j
  · subst j
    have h := iOriginalHeight_directed_same_child i q r hqi hrj
    linarith
  have hval : i.val≠j.val := fun h => hij (Fin.ext h)
  by_cases hlt : i.val<j.val
  · have hq := iOriginalTubeParameter_mem_child i q hqi
    have hr := iOriginalTubeParameter_mem_child j r hrj
    have hj : (i.val : ℝ)+1≤(j.val : ℝ) := by exact_mod_cast (show i.val+1≤j.val by omega)
    unfold iOriginalHeight
    linarith [hq.2,hr.1]
  · by_cases hadj : j.val+1=i.val
    · let k : Fin 48 := ⟨j.val,by omega⟩
      have hk0 : k.castSucc=j := Fin.ext rfl
      have hk1 : k.succ=i := Fin.ext (by dsimp [k]; omega)
      have h := iOriginalHeight_directed_adjacent k r q (by simpa only [hk0] using hrj)
        (by simpa only [hk1] using hqi)
      linarith
    · have hfar : j.val+1 < i.val := by omega
      have h := iOriginalHeight_directed_nonadjacent j i hfar r q hrj hqi
      linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iStrip_entry_parameter_progress
#print axioms RicciVerification.Grushin.Wu.iStrip_exit_parameter_progress
#print axioms RicciVerification.Grushin.Wu.iOriginalTube_entry_progress
#print axioms RicciVerification.Grushin.Wu.iOriginalTube_exit_progress
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_directed_adjacent
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_directed
