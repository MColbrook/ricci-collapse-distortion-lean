module

public import RicciVerification.GrushinCurveUpper

/-! Genuine entry/exit normal coordinates of every physical child box.
The clearance and endpoint-axis certificates are reduced by the kernel on
exact integers. They are then transferred to the actual similarity images. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def curveEntry (q : UnitSpace) : ℝ := q 2
def curveExit (k : CurveKind) (q : UnitSpace) : ℝ := if k=0 then 7-q 2 else 7/2-q 1
def curveChildSet (k : CurveKind) (j : Fin 49) : Set UnitSpace :=
  if k=0 then iChildBlock j else lChildBlock j

theorem curveChild_mem_child (k : CurveKind) (j : Fin 49) {q : UnitSpace}
    (hq : q∈curveParent (curveChildKind k j)) : curveChild k j q∈curveChildSet k j := by
  by_cases hk : k=0
  · simp only [curveChildSet,curveChild,hk,ite_true]
    apply Set.mem_image_of_mem
    by_cases h : UnitStraight iCoreVertices j <;>
      simpa [curveParent,curveChildKind,curveVertices,hk,h] using hq
  · simp only [curveChildSet,curveChild,hk,ite_false]
    apply Set.mem_image_of_mem
    by_cases h : UnitStraight lCoreVertices j <;>
      simpa [curveParent,curveChildKind,curveVertices,hk,h] using hq

theorem sourceCurveLimit_mem_child (k : CurveKind) (j : Fin 49) (t : CurveTime)
    (ht : t∈curveBand j) : sourceCurveLimit.val k t∈curveChildSet k j := by
  rw [sourceCurveLimit_selfsimilar k j t ht]
  exact curveChild_mem_child k j (sourceCurveLimit_mem_parent _ _)

/-- Integer clearance from the two actual parent-end faces. -/
theorem source_child_normal_clearance :
    (∀j : Fin 49,0<j.val → ∀a : Fin 2,1 ≤ (iChildBox j a).lower 2) ∧
    (∀j : Fin 49,0<j.val → ∀a : Fin 2,1 ≤ (lChildBox j a).lower 2) ∧
    (∀j : Fin 49,j.val<48 → ∀a : Fin 2,(iChildBox j a).upper 2 ≤ 97) ∧
    (∀j : Fin 49,j.val<48 → ∀a : Fin 2,(lChildBox j a).upper 1 ≤ 48) := by decide

theorem curveEntry_nonneg (k : CurveKind) {q : UnitSpace} (hq : q∈curveParent k) :
    0 ≤ curveEntry q := (curveParent_coordinate_bounds k hq).2.2.1

theorem curveExit_nonneg (k : CurveKind) {q : UnitSpace} (hq : q∈curveParent k) :
    0 ≤ curveExit k q := by
  have h := curveParent_coordinate_bounds k hq
  by_cases hk : k=0
  · simp only [curveExit,hk,ite_true]
    linarith [h.2.2.2]
  · simp only [curveExit,hk,ite_false]
    linarith [h.2.1.2]

theorem curveChild_entry_clearance (k : CurveKind) (j : Fin 49) (hj : 0<j.val)
    {q : UnitSpace} (hq : q∈curveChildSet k j) : (1/14 : ℝ) ≤ curveEntry q := by
  by_cases hk : k=0
  · simp only [curveChildSet,hk,ite_true] at hq
    rw [iChildBlock_eq_boxes] at hq
    have hb (a : Fin 2) (ha : q∈scaledIntegerBox 14 (iChildBox j a)) : (1/14 : ℝ) ≤ curveEntry q := by
      have hc : (1 : ℝ) ≤ ((iChildBox j a).lower 2 : ℝ) := by
        exact_mod_cast source_child_normal_clearance.1 j hj a
      exact (div_le_div_of_nonneg_right hc (by norm_num)).trans (ha 2).1
    rcases hq with h | h <;> exact hb _ h
  · simp only [curveChildSet,hk,ite_false] at hq
    rw [lChildBlock_eq_boxes] at hq
    have hb (a : Fin 2) (ha : q∈scaledIntegerBox 14 (lChildBox j a)) : (1/14 : ℝ) ≤ curveEntry q := by
      have hc : (1 : ℝ) ≤ ((lChildBox j a).lower 2 : ℝ) := by
        exact_mod_cast source_child_normal_clearance.2.1 j hj a
      exact (div_le_div_of_nonneg_right hc (by norm_num)).trans (ha 2).1
    rcases hq with h | h <;> exact hb _ h

theorem curveChild_exit_clearance (k : CurveKind) (j : Fin 49) (hj : j.val<48)
    {q : UnitSpace} (hq : q∈curveChildSet k j) : (1/14 : ℝ) ≤ curveExit k q := by
  by_cases hk : k=0
  · simp only [curveChildSet,hk,ite_true] at hq
    simp only [curveExit,hk,ite_true]
    rw [iChildBlock_eq_boxes] at hq
    have hb (a : Fin 2) (ha : q∈scaledIntegerBox 14 (iChildBox j a)) : (1/14 : ℝ) ≤ 7-q 2 := by
      have hc : ((iChildBox j a).upper 2 : ℝ) ≤ 97 := by
        exact_mod_cast source_child_normal_clearance.2.2.1 j hj a
      have hh := (ha 2).2
      linarith
    rcases hq with h | h <;> exact hb _ h
  · simp only [curveChildSet,hk,ite_false] at hq
    simp only [curveExit,hk,ite_false]
    rw [lChildBlock_eq_boxes] at hq
    have hb (a : Fin 2) (ha : q∈scaledIntegerBox 14 (lChildBox j a)) : (1/14 : ℝ) ≤ 7/2-q 1 := by
      have hc : ((lChildBox j a).upper 1 : ℝ) ≤ 48 := by
        exact_mod_cast source_child_normal_clearance.2.2.2 j hj a
      have hh := (ha 1).2
      linarith
    rcases hq with h | h <;> exact hb _ h

theorem curveChildKind_first (k : CurveKind) : curveChildKind k 0=0 := by fin_cases k <;> decide
theorem curveChildKind_last (k : CurveKind) : curveChildKind k 48=0 := by fin_cases k <;> decide

theorem curveChild_first_entry (k : CurveKind) (q : UnitSpace) :
    curveEntry (curveChild k 0 q)=curveEntry q/7 := by
  fin_cases k
  · have h := unitSimilarity_apply_perm (unitPoint iCoreVertices 0 0) (iUnitPermutation 0)
      (unitNeg iCoreVertices 0) q 2
    have hh : iUnitPermutation 0 2=2 := by decide
    have hp : gridCoord (unitPoint iCoreVertices 0 0) 2=0 := by decide
    have hn : unitNeg iCoreVertices 0 2=false := by decide
    rw [hh,hp,hn] at h
    norm_num only [Int.cast_zero,zero_div,zero_add,Bool.false_eq_true,ite_false] at h
    change iChildMap 0 q 2=q 2/7
    change iChildMap 0 q 2=(1/7)*q 2 at h
    linarith
  · have h := unitSimilarity_apply_perm (unitPoint lCoreVertices 0 0) (lUnitPermutation 0)
      (unitNeg lCoreVertices 0) q 2
    have hh : lUnitPermutation 0 2=2 := by decide
    have hp : gridCoord (unitPoint lCoreVertices 0 0) 2=0 := by decide
    have hn : unitNeg lCoreVertices 0 2=false := by decide
    rw [hh,hp,hn] at h
    norm_num only [Int.cast_zero,zero_div,zero_add,Bool.false_eq_true,ite_false] at h
    change lChildMap 0 q 2=q 2/7
    change lChildMap 0 q 2=(1/7)*q 2 at h
    linarith

theorem curveChild_last_exit (k : CurveKind) (q : UnitSpace) :
    curveExit k (curveChild k 48 q)=curveExit 0 q/7 := by
  fin_cases k
  · have h := unitSimilarity_apply_perm (unitPoint iCoreVertices 48 0) (iUnitPermutation 48)
      (unitNeg iCoreVertices 48) q 2
    have hh : iUnitPermutation 48 2=2 := by decide
    have hp : gridCoord (unitPoint iCoreVertices 48 0) 2=12 := by decide
    have hn : unitNeg iCoreVertices 48 2=false := by decide
    rw [hh,hp,hn] at h
    norm_num only [Int.cast_ofNat,Bool.false_eq_true,ite_false] at h
    change 7-iChildMap 48 q 2=(7-q 2)/7
    change iChildMap 48 q 2=6+(1/7)*q 2 at h
    linarith
  · have h := unitSimilarity_apply_perm (unitPoint lCoreVertices 48 0) (lUnitPermutation 48)
      (unitNeg lCoreVertices 48) q 2
    have hh : lUnitPermutation 48 2=1 := by decide
    have hp : gridCoord (unitPoint lCoreVertices 48 0) 1=5 := by decide
    have hn : unitNeg lCoreVertices 48 2=false := by decide
    rw [hh,hp,hn] at h
    norm_num only [Int.cast_ofNat,Bool.false_eq_true,ite_false] at h
    change 7/2-lChildMap 48 q 1=(7-q 2)/7
    change lChildMap 48 q 1=5/2+(1/7)*q 2 at h
    linarith

end RicciVerification.Grushin.Wu
end
