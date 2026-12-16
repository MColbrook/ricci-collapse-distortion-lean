module

public import RicciVerification.GrushinLocalHeightParameter
public import RicciVerification.GrushinVerticalScalarOrder

/-! Actual oriented entry-coordinate suppliers and adjacent I-frame matching.
The finite certificate includes the signed physical affine offsets, not just
unoriented axes or endpoint frame matrices. It reduces in the Lean kernel.
The resulting transition identity holds for every real reference input. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def iEntryScalar (j : Fin 49) (q : UnitSpace) : ℝ := (iSimilarityHomeomorph j).symm q 2/7

 theorem iEntryScalar_lipschitz (j : Fin 49) : LipschitzWith 1 (iEntryScalar j) := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  have h := coordinate_abs_sub_le_dist ((iSimilarityHomeomorph j).symm q) ((iSimilarityHomeomorph j).symm r) 2
  rw [iSimilarity_inverse_dist] at h
  change |((iSimilarityHomeomorph j).symm q 2)/7-((iSimilarityHomeomorph j).symm r 2)/7|≤(1 : ℝ)*dist q r
  rw [show ((iSimilarityHomeomorph j).symm q 2)/7-((iSimilarityHomeomorph j).symm r 2)/7=
    (((iSimilarityHomeomorph j).symm q 2)-((iSimilarityHomeomorph j).symm r 2))/7 by ring,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ)<7)]
  linarith

 theorem iEntryScalar_vertical_mono (j : Fin 49) {q r : UnitSpace}
    (hxy : crossCoordinates q=crossCoordinates r) (hz : q 2≤r 2) :
    iEntryScalar j q≤ iEntryScalar j r := by
  have h := iSimilarity_inverse_vertical_mono j 2 (source_i_height_directions j).1 hxy hz
  unfold iEntryScalar
  linarith

 theorem iEntryScalar_directed (j : Fin 49) (q r : UnitSpace) :
    iEntryScalar j q-iEntryScalar j r≤directedHeightCost q r := by
  simpa only [NNReal.coe_one,one_mul] using
    vertical_mono_lipschitz_directed (iEntryScalar_lipschitz j)
      (fun hxy hz => iEntryScalar_vertical_mono j hxy hz) q r

/-- The actual next incoming coordinate has exactly the current outgoing
permutation, sign and physical affine offset. All numbers remain integers. -/
theorem source_i_entry_transition_codes :
    ∀j : Fin 48,
      let k : Fin 3 := if UnitStraight iCoreVertices j.castSucc then 2 else 1
      iUnitPermutation j.succ 2=iUnitPermutation j.castSucc k ∧
      unitNeg iCoreVertices j.succ 2=unitNeg iCoreVertices j.castSucc k ∧
      (if unitNeg iCoreVertices j.succ 2 then
        -(gridCoord (unitPoint iCoreVertices j.castSucc 0) (iUnitPermutation j.succ 2)-
          gridCoord (unitPoint iCoreVertices j.succ 0) (iUnitPermutation j.succ 2))
       else gridCoord (unitPoint iCoreVertices j.castSucc 0) (iUnitPermutation j.succ 2)-
          gridCoord (unitPoint iCoreVertices j.succ 0) (iUnitPermutation j.succ 2))=
        if UnitStraight iCoreVertices j.castSucc then -2 else -1 := by decide

private theorem signed_projection_transition (B : Bool) (x o a u C : ℝ)
    (hx : x=a+(1/7)*(if B then -u else u))
    (hoff : (if B then -(a-o) else a-o)= -C/7) :
    (if B then -7*(x-o) else 7*(x-o))/7=(u-C)/7 := by
  cases B <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hx hoff ⊢ <;> linarith

/-- Exact oriented transition on the entire current reference space, with
end height7 for a straight child and end outgoing coordinate7/2 for a bend. -/
theorem iEntryScalar_child_transition (j : Fin 48) (u : UnitSpace) :
    iEntryScalar j.succ (iChildMap j.castSucc u)=
      if UnitStraight iCoreVertices j.castSucc then (u 2-7)/7 else (u 1-7/2)/7 := by
  let k : Fin 3 := if UnitStraight iCoreVertices j.castSucc then 2 else 1
  let C : ℝ := if UnitStraight iCoreVertices j.castSucc then 7 else 7/2
  obtain ⟨hp,hn,hoff⟩ := source_i_entry_transition_codes j
  change iUnitPermutation j.succ 2=iUnitPermutation j.castSucc k at hp
  change unitNeg iCoreVertices j.succ 2=unitNeg iCoreVertices j.castSucc k at hn
  have hF := iChildMap_apply_permutation j.castSucc u k
  rw [←hp,←hn] at hF
  have hOffR := congrArg (fun z : ℤ => (z : ℝ)) hoff
  push_cast at hOffR
  have hOff :
      (if unitNeg iCoreVertices j.succ 2 then
        -(corePoint (unitPoint iCoreVertices j.castSucc 0) (iUnitPermutation j.succ 2)-
          corePoint (unitPoint iCoreVertices j.succ 0) (iUnitPermutation j.succ 2))
       else corePoint (unitPoint iCoreVertices j.castSucc 0) (iUnitPermutation j.succ 2)-
          corePoint (unitPoint iCoreVertices j.succ 0) (iUnitPermutation j.succ 2))= -C/7 := by
    simp only [corePoint_apply]
    dsimp [C]
    split_ifs at hOffR ⊢ <;> norm_num at * <;> linarith
  have hc := signed_projection_transition (unitNeg iCoreVertices j.succ 2) _ _ _ (u k) C hF hOff
  unfold iEntryScalar
  rw [iSimilarity_inverse_coordinate]
  by_cases hs : UnitStraight iCoreVertices j.castSucc
  · simpa only [k,C,hs,ite_true] using hc
  · simpa only [k,C,hs,ite_false] using hc

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iEntryScalar_lipschitz
#print axioms RicciVerification.Grushin.Wu.iEntryScalar_vertical_mono
#print axioms RicciVerification.Grushin.Wu.iEntryScalar_directed
#print axioms RicciVerification.Grushin.Wu.source_i_entry_transition_codes
#print axioms RicciVerification.Grushin.Wu.iEntryScalar_child_transition
