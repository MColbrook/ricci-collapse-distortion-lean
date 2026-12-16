module

public import RicciVerification.GrushinCurveEndpointLower

/-! Actual signed normal separation at every consecutive pair of physical
child similarities. The axis matching is a kernel-checked finite certificate;
the comparison uses a genuine Euclidean coordinate functional. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def curvePermutation (k : CurveKind) (j : Fin 49) : Fin 3≃Fin 3 :=
  if k=0 then iUnitPermutation j else lUnitPermutation j
def curveNegative (k : CurveKind) (j : Fin 49) : Fin 3→Bool :=
  if k=0 then unitNeg iCoreVertices j else unitNeg lCoreVertices j
def curveOrigin (k : CurveKind) (j : Fin 49) : GridPoint :=
  if k=0 then unitPoint iCoreVertices j 0 else unitPoint lCoreVertices j 0
def curveExitAxis (k : CurveKind) : Fin 3 := if k=0 then 2 else 1
def curveExitLength (k : CurveKind) : ℝ := if k=0 then 7 else 7/2

theorem curveExit_eq (k : CurveKind) (q : UnitSpace) :
    curveExit k q=curveExitLength k-q (curveExitAxis k) := by
  by_cases hk : k=0 <;> simp [curveExit,curveExitLength,curveExitAxis,hk]

theorem curveEndpoint_exit_axis (k : CurveKind) :
    curveEndpoint k (curveExitAxis k)=curveExitLength k := by
  by_cases hk : k=0 <;> norm_num [curveEndpoint,curveExitLength,curveExitAxis,stripPoint,hk]

theorem curveChild_apply_perm (k : CurveKind) (j : Fin 49) (q : UnitSpace) (e : Fin 3) :
    curveChild k j q (curvePermutation k j e)=
      (gridCoord (curveOrigin k j) (curvePermutation k j e) : ℝ)/2+
        (1/7)*(if curveNegative k j e then -q e else q e) := by
  by_cases hk : k=0
  · simpa only [curveChild,curvePermutation,curveOrigin,curveNegative,hk,ite_true,iChildMap] using
      unitSimilarity_apply_perm (unitPoint iCoreVertices j 0) (iUnitPermutation j)
        (unitNeg iCoreVertices j) q e
  · simpa only [curveChild,curvePermutation,curveOrigin,curveNegative,hk,ite_false,lChildMap] using
      unitSimilarity_apply_perm (unitPoint lCoreVertices j 0) (lUnitPermutation j)
        (unitNeg lCoreVertices j) q e

/-- The exit normal and the next entry normal are the same oriented axis. -/
theorem source_curve_normal_seams :
    ∀(k : CurveKind)(i : Fin 48),
      curvePermutation k i.castSucc (curveExitAxis (curveChildKind k i.castSucc))=
        curvePermutation k i.succ 2 ∧
      curveNegative k i.castSucc (curveExitAxis (curveChildKind k i.castSucc))=
        curveNegative k i.succ 2 := by decide

/-- The sum of the two physical face-normal clearances is bounded by the
actual distance between the two adjacent child images. No inverse bound is
assumed for these images. -/
theorem curveChild_normal_gap (k : CurveKind) (i : Fin 48) (q q' : UnitSpace) :
    (curveExit (curveChildKind k i.castSucc) q+curveEntry q')/7 ≤
      dist (curveChild k i.castSucc q) (curveChild k i.succ q') := by
  let e := curveExitAxis (curveChildKind k i.castSucc)
  let r := curvePermutation k i.castSucc e
  let a := (gridCoord (curveOrigin k i.castSucc) r : ℝ)/2
  let b := (gridCoord (curveOrigin k i.succ) r : ℝ)/2
  let n := curveNegative k i.castSucc e
  let L := curveExitLength (curveChildKind k i.castSucc)
  have he : curveEndpoint (curveChildKind k i.castSucc) e=L :=
    curveEndpoint_exit_axis _
  have hp : r=curvePermutation k i.succ 2 := (source_curve_normal_seams k i).1
  have hn : n=curveNegative k i.succ 2 := (source_curve_normal_seams k i).2
  have hf (x : UnitSpace) : curveChild k i.castSucc x r=a+(1/7)*(if n then -x e else x e) :=
    curveChild_apply_perm k i.castSucc x e
  have hg (x : UnitSpace) : curveChild k i.succ x r=b+(1/7)*(if n then -x 2 else x 2) := by
    have h := curveChild_apply_perm k i.succ x 2
    rw [←hp,←hn] at h
    exact h
  have hs : a+(1/7)*(if n then -L else L)=b := by
    have h := congrArg (fun x : UnitSpace => x r) (curveChild_endpoint_seam k i)
    rw [hf,hg,he] at h
    simpa only [PiLp.zero_apply,neg_zero,ite_self,mul_zero,add_zero] using h
  have hd := coordinate_abs_sub_le_dist (curveChild k i.castSucc q) (curveChild k i.succ q') r
  rw [hf,hg] at hd
  rw [curveExit_eq]
  change (L-q e+q' 2)/7 ≤ _
  by_cases hz : n=true
  · simp only [hz,ite_true] at hs hd
    have hh := le_abs_self (a+(1/7)*(-q e)-(b+(1/7)*(-q' 2)))
    linarith
  · have hz' : n=false := Bool.eq_false_iff.mpr hz
    simp only [hz',Bool.false_eq_true,ite_false] at hs hd
    have hh := neg_le_abs (a+(1/7)*q e-(b+(1/7)*q' 2))
    linarith

/-- Nonconsecutive actual child images have an absolute physical gap. -/
theorem curveChildSet_nonadjacent_gap (k : CurveKind) {i j : Fin 49} (hij : i.val+1<j.val)
    {q q' : UnitSpace} (hq : q∈curveChildSet k i) (hq' : q'∈curveChildSet k j) :
    (1/14 : ℝ) ≤ dist q q' := by
  by_cases hk : k=0
  · simp only [curveChildSet,hk,ite_true] at hq hq'
    rw [iChildBlock_eq_boxes] at hq hq'
    rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;>
      exact IntegerBox.actual_distance_gap (source_child_box_gaps.1 i j hij _ _) hq hq'
  · simp only [curveChildSet,hk,ite_false] at hq hq'
    rw [lChildBlock_eq_boxes] at hq hq'
    rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;>
      exact IntegerBox.actual_distance_gap (source_child_box_gaps.2 i j hij _ _) hq hq'

end RicciVerification.Grushin.Wu
end
