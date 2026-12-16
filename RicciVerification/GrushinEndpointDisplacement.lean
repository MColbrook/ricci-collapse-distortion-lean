module

public import RicciVerification.GrushinMixedReferenceBridge

/-! Exact endpoint-half displacement formulas for the ORIGINAL actual
child and strip maps, retaining all real transverse inputs and twists.
Pure original-map identities hold on whole half-lines of source height;
source membership for a later physical interface remains separate. These
are not sampled endpoint interpolations or assumed paired-slice formulas.
Canonical affine coordinate algebra reuses Mathlib, Apache2. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def coordinateUnitVector (k : Fin 3) : UnitSpace := WithLp.toLp 2 (fun r => if r=k then 1 else 0)
 def gridDirectionVector (v : GridPoint) : UnitSpace := WithLp.toLp 2 (fun r => (gridCoord v r : ℝ))
 def iChildExitAxis (j : Fin 49) : GridPoint :=
    if UnitStraight iCoreVertices j then unitAxis iCoreVertices j 2 else unitAxis iCoreVertices j 1

 theorem iChildMap_translate_axis (j : Fin 49) (q : UnitSpace) (s : ℝ) (k : Fin 3) :
    iChildMap j (q+s • coordinateUnitVector k)=
      iChildMap j q+(s/7) • gridDirectionVector (unitAxis iCoreVertices j k) := by
  ext d
  rw [iChildMap_coordinate]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [iChildMap_coordinate]
  fin_cases k <;> norm_num [Fin.sum_univ_three,coordinateUnitVector,gridDirectionVector,PiLp.add_apply,
    PiLp.smul_apply] <;> ring

 theorem unitSpace_entry_displacement (q : UnitSpace) :
    q=stripPoint (q 0) (q 1) 0+q 2 • coordinateUnitVector 2 := by
  ext d
  fin_cases d <;> simp [stripPoint,coordinateUnitVector,PiLp.add_apply,PiLp.smul_apply]

 theorem unitSpace_exit_displacement (q : UnitSpace) :
    q=stripPoint (q 0) (q 1) 7+(q 2-7) • coordinateUnitVector 2 := by
  ext d
  fin_cases d <;> simp [stripPoint,coordinateUnitVector,PiLp.add_apply,PiLp.smul_apply]

 theorem lBend_entry_half_displacement (q : UnitSpace) (hq : q 2≤7/2) :
    lBend q=stripPoint (q 0) (q 1) 0+(q 2*(1-(2/7)*q 1)) • coordinateUnitVector 2 := by
  have hm : max (q 2-7/2) 0=0 := max_eq_right (by linarith)
  have hn : min (q 2) (7/2)=q 2 := min_eq_left hq
  ext d
  fin_cases d <;> norm_num [lBend,bendY,bendZ,hm,hn,stripPoint,coordinateUnitVector,PiLp.add_apply,
    PiLp.smul_apply] <;> ring

 theorem lBend_exit_half_displacement (q : UnitSpace) (hq : 7/2≤q 2) :
    lBend q=stripPoint (q 0) (7/2) (7/2-q 1)+((q 2-7)*(1-(2/7)*q 1)) • coordinateUnitVector 1 := by
  have hm : max (q 2-7/2) 0=q 2-7/2 := max_eq_left (by linarith)
  have hn : min (q 2) (7/2)=7/2 := min_eq_right hq
  ext d
  fin_cases d <;> norm_num [lBend,bendY,bendZ,hm,hn,stripPoint,coordinateUnitVector,PiLp.add_apply,
    PiLp.smul_apply] <;> ring

 theorem iReferenceChild_entry_half_displacement (j : Fin 49) (q : UnitSpace) (hq : q 2≤7/2) :
    iReferenceChildMap j q=iReferenceChildMap j (stripPoint (q 0) (q 1) 0)+
      ((q 2/7)*(if UnitStraight iCoreVertices j then 1 else 1-(2/7)*q 1)) •
        gridDirectionVector (unitAxis iCoreVertices j 2) := by
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [iReferenceChildMap,ite_eq_left hs]
    have h := congrArg (iChildMap j) (unitSpace_entry_displacement q)
    rw [iChildMap_translate_axis] at h
    simpa only [mul_one] using h
  · simp only [iReferenceChildMap,ite_eq_right hs,lBend_entry_plane]
    have h := congrArg (iChildMap j) (lBend_entry_half_displacement q hq)
    rw [iChildMap_translate_axis] at h
    rw [show (q 2*(1-(2/7)*q 1))/7=(q 2/7)*(1-(2/7)*q 1) by ring] at h
    exact h

 theorem iReferenceChild_exit_half_displacement (j : Fin 49) (q : UnitSpace) (hq : 7/2≤q 2) :
    iReferenceChildMap j q=iReferenceChildMap j (stripPoint (q 0) (q 1) 7)+
      (((q 2-7)/7)*(if UnitStraight iCoreVertices j then 1 else 1-(2/7)*q 1)) •
        gridDirectionVector (iChildExitAxis j) := by
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [iReferenceChildMap,iChildExitAxis,ite_eq_left hs]
    have h := congrArg (iChildMap j) (unitSpace_exit_displacement q)
    rw [iChildMap_translate_axis] at h
    simpa only [mul_one] using h
  · simp only [iReferenceChildMap,iChildExitAxis,ite_eq_right hs,lBend_exit_plane]
    have h := congrArg (iChildMap j) (lBend_exit_half_displacement q hq)
    rw [iChildMap_translate_axis] at h
    rw [show ((q 2-7)*(1-(2/7)*q 1))/7=((q 2-7)/7)*(1-(2/7)*q 1) by ring] at h
    exact h

 theorem iStripMap_entry_half_displacement (j : Fin 49) (a b s : ℝ) (hs : s≤1/2) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+s))=iStripMap j (stripPoint a b (j.val : ℝ))+
      (s*(if UnitStraight iCoreVertices j then 1 else 1-2*quarterY (iChildTwist j) a b)) •
        gridDirectionVector (unitAxis iCoreVertices j 2) := by
  let Q := stripPoint (7*quarterX (iChildTwist j) a b) (7*quarterY (iChildTwist j) a b) (7*s)
  have h := iReferenceChild_entry_half_displacement j Q (by change 7*s≤7/2;linarith)
  have hL : iReferenceChildMap j Q=iStripMap j (stripPoint a b ((j.val : ℝ)+s)) :=
    (iStripMap_parameter_formula j a b s).symm
  have hR : iReferenceChildMap j (stripPoint (Q 0) (Q 1) 0)=iStripMap j (stripPoint a b (j.val : ℝ)) := by
    change iReferenceChildMap j (stripPoint (7*quarterX (iChildTwist j) a b)
      (7*quarterY (iChildTwist j) a b) 0)=iStripMap j (stripPoint a b (j.val : ℝ))
    simpa only [iReferenceChildMap,mul_zero,add_zero] using (iStripMap_parameter_formula j a b 0).symm
  have hc : (Q 2/7)*(if UnitStraight iCoreVertices j then 1 else 1-(2/7)*Q 1)=
      s*(if UnitStraight iCoreVertices j then 1 else 1-2*quarterY (iChildTwist j) a b) := by
    change (7*s/7)*(if UnitStraight iCoreVertices j then 1 else 1-(2/7)*(7*quarterY (iChildTwist j) a b))=_
    split_ifs <;> ring
  rw [hL,hR,hc] at h
  exact h

 theorem iStripMap_exit_half_displacement (j : Fin 49) (a b s : ℝ) (hs : 1/2≤s) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+s))=iStripMap j (stripPoint a b ((j.val : ℝ)+1))+
      ((s-1)*(if UnitStraight iCoreVertices j then 1 else 1-2*quarterY (iChildTwist j) a b)) •
        gridDirectionVector (iChildExitAxis j) := by
  let Q := stripPoint (7*quarterX (iChildTwist j) a b) (7*quarterY (iChildTwist j) a b) (7*s)
  have h := iReferenceChild_exit_half_displacement j Q (by change 7/2≤7*s;linarith)
  have hL : iReferenceChildMap j Q=iStripMap j (stripPoint a b ((j.val : ℝ)+s)) :=
    (iStripMap_parameter_formula j a b s).symm
  have hR : iReferenceChildMap j (stripPoint (Q 0) (Q 1) 7)=iStripMap j (stripPoint a b ((j.val : ℝ)+1)) := by
    change iReferenceChildMap j (stripPoint (7*quarterX (iChildTwist j) a b)
      (7*quarterY (iChildTwist j) a b) 7)=iStripMap j (stripPoint a b ((j.val : ℝ)+1))
    simpa only [iReferenceChildMap,mul_one] using (iStripMap_parameter_formula j a b 1).symm
  have hc : ((Q 2-7)/7)*(if UnitStraight iCoreVertices j then 1 else 1-(2/7)*Q 1)=
      (s-1)*(if UnitStraight iCoreVertices j then 1 else 1-2*quarterY (iChildTwist j) a b) := by
    change ((7*s-7)/7)*(if UnitStraight iCoreVertices j then 1 else 1-(2/7)*(7*quarterY (iChildTwist j) a b))=_
    split_ifs <;> ring
  rw [hL,hR,hc] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iChildMap_translate_axis
#print axioms RicciVerification.Grushin.Wu.unitSpace_entry_displacement
#print axioms RicciVerification.Grushin.Wu.unitSpace_exit_displacement
#print axioms RicciVerification.Grushin.Wu.lBend_entry_half_displacement
#print axioms RicciVerification.Grushin.Wu.lBend_exit_half_displacement
#print axioms RicciVerification.Grushin.Wu.iReferenceChild_entry_half_displacement
#print axioms RicciVerification.Grushin.Wu.iReferenceChild_exit_half_displacement
#print axioms RicciVerification.Grushin.Wu.iStripMap_entry_half_displacement
#print axioms RicciVerification.Grushin.Wu.iStripMap_exit_half_displacement
