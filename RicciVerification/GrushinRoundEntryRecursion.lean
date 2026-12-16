module

public import RicciVerification.GrushinRoundCapHomeomorph

/-! Exact first-child entry recursion for the ACTUAL solid limit, and
positive entry clearance once source height reaches1/49. The ambiguous
closed seam at source height1/49 is handled by the actual filled cap,
not by an unsupported strict choice of the longitudinal cell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundHeightCell_lt_first (s : AngularContractionTime) (hs : (s : ℝ)<(1/49 : ℝ)) :
    roundHeightCell s=0 := by
  have h := (roundHeightCell_bounds s).1
  have hr : ((roundHeightCell s).val : ℝ)<1 := by linarith only [h,hs]
  have hn : (roundHeightCell s).val<1 := by exact_mod_cast hr
  apply Fin.ext
  change (roundHeightCell s).val=0
  omega

 theorem roundSolidChildPreimage_first_height (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ))
    (hj : roundHeightCell (roundSolidLevel q)=0) :
    (roundSolidChildPreimage q hr : UnitSpace) 2=49*(q : UnitSpace) 2 := by
  change 49*(q : UnitSpace) 2-((roundHeightCell (roundSolidLevel q)).val : ℝ)=49*(q : UnitSpace) 2
  rw [hj]
  norm_num

 theorem roundSolidLimit_first_child (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidSourceChild 0 q)=
      stripPoint (roundSolidLimit false q 0/7) (roundSolidLimit false q 1/7) (roundSolidLimit false q 2/7) := by
  rw [roundSolidLimit_sourceChild]
  unfold roundSolidChildLimit
  rw [if_pos (roundPrototypeStraight_endpoints k).1,roundPrototypeChild_first_apply]

 theorem roundSolidLimit_first_child_entry (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidSourceChild 0 q) 2=roundSolidLimit false q 2/7 := by
  rw [roundSolidLimit_first_child]
  rfl

 theorem roundSolidLimit_entry_recursion (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ)) (ht : (q : UnitSpace) 2<(1/49 : ℝ)) :
    roundSolidLimit k q 2=roundSolidLimit false (roundSolidChildPreimage q hr) 2/7 := by
  have hj : roundHeightCell (roundSolidLevel q)=0 := roundHeightCell_lt_first (roundSolidLevel q) ht
  have he := roundSolidSourceChild_preimage q hr
  rw [hj] at he
  have h := roundSolidLimit_first_child_entry k (roundSolidChildPreimage q hr)
  rwa [he] at h

 theorem roundSolidLimit_height_ge_first_entry_clearance (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤(1/49 : ℝ)) (ht : (1/49 : ℝ)≤(q : UnitSpace) 2) :
    (1/14 : ℝ)≤roundSolidLimit k q 2 := by
  let j := roundHeightCell (roundSolidLevel q)
  let p := roundSolidChildPreimage q hr
  have he : roundSolidSourceChild j p=q := roundSolidSourceChild_preimage q hr
  by_cases hj : j=0
  · have hb := (roundHeightCell_bounds (roundSolidLevel q)).2
    change 49*(q : UnitSpace) 2≤(j.val : ℝ)+1 at hb
    rw [hj] at hb
    have hp : (p : UnitSpace) 2=1 := by
      change (roundSolidChildPreimage q hr : UnitSpace) 2=1
      rw [roundSolidChildPreimage_first_height q hr hj]
      norm_num only [Fin.val_zero,Nat.cast_zero] at hb
      linarith only [hb,ht]
    have hpCap := roundSolidCylinder_eq_cap p true hp
    have hI : roundSolidLimit false p 2=7 := by
      rw [hpCap,roundSolidLimit_I_cap_one] <;> rfl
    rw [hj] at he
    have h := roundSolidLimit_first_child_entry k p
    rw [he,hI] at h
    linarith only [h]
  · have hjpos : 0<j.val := by
      have hn : j.val≠0 := by intro hz;apply hj;exact Fin.ext hz
      omega
    have h := roundSolidLimit_child_entry_clearance k j hjpos p
    rwa [he] at h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundHeightCell_lt_first
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_first_height
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_first_child
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_first_child_entry
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_entry_recursion
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_height_ge_first_entry_clearance
