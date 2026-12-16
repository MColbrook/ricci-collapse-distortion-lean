module

public import RicciVerification.GrushinRoundEntryRecursion

/-! Exact LAST-child exit recursion for the ACTUAL solid limit. The L
exit is7/2-Y, while the I exit is7-Z; their different affine last-child
formulas give the SAME output-normal scaling by1/7. Closed seam choice
is handled by the actual filled bottom cap of the reference I map. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundHeightCell_gt_last (s : AngularContractionTime) (hs : (48/49 : ℝ)<(s : ℝ)) :
    roundHeightCell s=48 := by
  have h := (roundHeightCell_bounds s).2
  have hr : (47 : ℝ)<((roundHeightCell s).val : ℝ) := by linarith only [h,hs]
  have hn : 47<(roundHeightCell s).val := by exact_mod_cast hr
  have hb := (roundHeightCell s).isLt
  apply Fin.ext
  change (roundHeightCell s).val=48
  omega

 theorem roundSolidChildPreimage_last_height (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ))
    (hj : roundHeightCell (roundSolidLevel q)=48) :
    (roundSolidChildPreimage q hr : UnitSpace) 2=49*(q : UnitSpace) 2-48 := by
  change 49*(q : UnitSpace) 2-((roundHeightCell (roundSolidLevel q)).val : ℝ)=49*(q : UnitSpace) 2-48
  rw [hj]
  norm_num

 theorem roundSolidChildPreimage_last_complement (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ))
    (hj : roundHeightCell (roundSolidLevel q)=48) :
    1-(roundSolidChildPreimage q hr : UnitSpace) 2=49*(1-(q : UnitSpace) 2) := by
  rw [roundSolidChildPreimage_last_height q hr hj]
  ring

 theorem roundSolidLimit_last_child (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidSourceChild 48 q)=
      if k then stripPoint (roundSolidLimit false q 0/7) (5/2+roundSolidLimit false q 2/7) (7/2-roundSolidLimit false q 1/7)
      else stripPoint (roundSolidLimit false q 0/7) (roundSolidLimit false q 1/7) (6+roundSolidLimit false q 2/7) := by
  rw [roundSolidLimit_sourceChild]
  unfold roundSolidChildLimit
  rw [if_pos (roundPrototypeStraight_endpoints k).2,roundPrototypeChild_last_apply]

 theorem roundSolidLimit_last_child_exit (k : Bool) (q : roundSolidCylinder) :
    curveExit (roundPrototypeCurveKind k) (roundSolidLimit k (roundSolidSourceChild 48 q))=
      curveExit (roundPrototypeCurveKind false) (roundSolidLimit false q)/7 := by
  rw [roundSolidLimit_last_child]
  cases k <;> norm_num [roundPrototypeCurveKind,curveExit,stripPoint] <;> ring

 theorem roundSolidLimit_exit_recursion (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ)) (ht : (48/49 : ℝ)<(q : UnitSpace) 2) :
    curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q)=
      curveExit (roundPrototypeCurveKind false) (roundSolidLimit false (roundSolidChildPreimage q hr))/7 := by
  have hj : roundHeightCell (roundSolidLevel q)=48 := roundHeightCell_gt_last (roundSolidLevel q) ht
  have he := roundSolidSourceChild_preimage q hr
  rw [hj] at he
  have h := roundSolidLimit_last_child_exit k (roundSolidChildPreimage q hr)
  rwa [he] at h

 theorem roundSolidLimit_height_le_last_exit_clearance (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ)) (ht : (q : UnitSpace) 2≤(48/49 : ℝ)) :
    (1/14 : ℝ)≤curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q) := by
  let j := roundHeightCell (roundSolidLevel q)
  let p := roundSolidChildPreimage q hr
  have he : roundSolidSourceChild j p=q := roundSolidSourceChild_preimage q hr
  by_cases hj : j=48
  · have hb := (roundHeightCell_bounds (roundSolidLevel q)).1
    change (j.val : ℝ)≤49*(q : UnitSpace) 2 at hb
    rw [hj] at hb
    have hp : (p : UnitSpace) 2=0 := by
      change (roundSolidChildPreimage q hr : UnitSpace) 2=0
      rw [roundSolidChildPreimage_last_height q hr hj]
      norm_num at hb
      linarith only [hb,ht]
    have hpCap := roundSolidCylinder_eq_cap p false hp
    have hI : roundSolidLimit false p 2=0 := by
      rw [hpCap,roundSolidLimit_I_cap_zero] <;> rfl
    have hN : curveExit (roundPrototypeCurveKind false) (roundSolidLimit false p)=7 := by
      change 7-roundSolidLimit false p 2=7
      rw [hI,sub_zero]
    rw [hj] at he
    have h := roundSolidLimit_last_child_exit k p
    rw [he,hN] at h
    linarith only [h]
  · have hjlt : j.val<48 := by
      have hn : j.val≠48 := by intro hz;apply hj;exact Fin.ext hz
      have hb := j.isLt
      omega
    have h := roundSolidLimit_child_exit_clearance k j hjlt p
    rwa [he] at h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundHeightCell_gt_last
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_last_height
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_last_complement
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_last_child
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_last_child_exit
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_recursion
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_height_le_last_exit_clearance
