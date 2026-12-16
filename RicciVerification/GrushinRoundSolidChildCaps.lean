module

public import RicciVerification.GrushinRoundSolidCapQuarter
public import RicciVerification.GrushinChildShellCapSeams

/-! Actual child-limit maps on FULL filled caps, including the axis.
The common quarter-equivariant profile turns both child kinds into the
original raw strip chart. Thus original whole-strip seams pay agreement
on every shared filled disk. No continuity of the cell selector is used. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 def roundSolidChildLimit (k : Bool) (j : Fin 49) (q : roundSolidCylinder) : UnitSpace :=
    roundPrototypeChild k j (if roundPrototypeStraight k j then
      quarterInput (roundPrototypeTwist k j) (roundSolidLimit false q)
     else roundSolidLimit true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q))

 def roundPrototypeStripMap (k : Bool) (j : Fin 49) (q : UnitSpace) : UnitSpace :=
    if k then lStripMap j q else iStripMap j q

 theorem roundPrototypeStripMap_sourceToStrip (k : Bool) (j : Fin 49) (p : UnitSpace) :
    roundPrototypeStripMap k j (sourceToStrip j p)=
      roundPrototypeChild k j (if roundPrototypeStraight k j then
        quarterInput (roundPrototypeTwist k j) p else lBend (quarterInput (roundPrototypeTwist k j) p)) := by
  cases k
  · by_cases hs : UnitStraight iCoreVertices j <;>
      simp [roundPrototypeStripMap,roundPrototypeChild,roundPrototypeStraight,roundPrototypeTwist,
        iStripMap,hs,stripToSource_sourceToStrip_point]
  · by_cases hs : UnitStraight lCoreVertices j <;>
      simp [roundPrototypeStripMap,roundPrototypeChild,roundPrototypeStraight,roundPrototypeTwist,
        lStripMap,hs,stripToSource_sourceToStrip_point]

 theorem roundSolidLimit_I_caps (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidLimit false (roundSolidCapPoint x hx top)=
      joinCrossHeight (roundSolidCapProfile x hx) (if top then 7 else 0) := by
  cases top
  · exact roundSolidLimit_I_cap_zero x hx
  · exact roundSolidLimit_I_cap_one x hx

 theorem roundSolidLimit_L_caps_bend (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidLimit true (roundSolidCapPoint x hx top)=
      lBend (joinCrossHeight (roundSolidCapProfile x hx) (if top then 7 else 0)) := by
  cases top
  · simpa only [Bool.false_eq_true,ite_false,lBend_joinCrossHeight_zero] using roundSolidLimit_L_cap_zero x hx
  · simpa only [ite_true,lBend_joinCrossHeight_seven] using roundSolidLimit_L_cap_one x hx

 theorem roundSolidChildLimit_cap (k : Bool) (j : Fin 49) (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidChildLimit k j (roundSolidCapPoint x hx top)=
      roundPrototypeStripMap k j (sourceToStrip j
        (joinCrossHeight (roundSolidCapProfile x hx) (if top then 7 else 0))) := by
  rw [roundPrototypeStripMap_sourceToStrip]
  unfold roundSolidChildLimit
  by_cases hs : roundPrototypeStraight k j
  · rw [if_pos hs,if_pos hs,roundSolidLimit_I_caps]
  · rw [if_neg hs,if_neg hs,quarterRoundSolidHomeomorph_cap,roundSolidLimit_L_caps_bend,
      roundSolidCapProfile_quarter,quarterInput_joinCrossHeight]

 theorem sourceToStrip_join_cap (j : Fin 49) (x : CrossSpace) (top : Bool) :
    sourceToStrip j (joinCrossHeight x (if top then 7 else 0))=
      stripPoint (x 0/7) (x 1/7) ((j.val : ℝ)+(if top then 1 else 0)) := by
  ext r
  fin_cases r <;> cases top <;> norm_num [sourceToStrip,joinCrossHeight,stripPoint] <;> ring

 theorem roundSourceChildMap_filled_cap_seam (j : Fin 48) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSourceChildMap j.castSucc (roundSolidCapPoint x hx true : UnitSpace)=
      roundSourceChildMap j.succ (roundSolidCapPoint x hx false : UnitSpace) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [roundSolidCapPoint_apply,roundSolidCapPoint_apply]
  unfold roundSourceChildMap
  rw [crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight]
  change joinCrossHeight ((1/49 : ℝ) • x) (((j.val : ℝ)+1)/49)=
    joinCrossHeight ((1/49 : ℝ) • x) (((j.succ.val : ℝ)+0)/49)
  rw [ht,add_zero]

 theorem roundSolidChildLimit_filled_cap_seam (k : Bool) (j : Fin 48) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidChildLimit k j.castSucc (roundSolidCapPoint x hx true)=
      roundSolidChildLimit k j.succ (roundSolidCapPoint x hx false) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [roundSolidChildLimit_cap,roundSolidChildLimit_cap,sourceToStrip_join_cap,sourceToStrip_join_cap]
  change roundPrototypeStripMap k j.castSucc (stripPoint (roundSolidCapProfile x hx 0/7)
      (roundSolidCapProfile x hx 1/7) ((j.val : ℝ)+1))=
    roundPrototypeStripMap k j.succ (stripPoint (roundSolidCapProfile x hx 0/7)
      (roundSolidCapProfile x hx 1/7) ((j.succ.val : ℝ)+0))
  rw [ht,add_zero]
  cases k
  · exact iStripMap_whole_seam j _ _
  · exact lStripMap_whole_seam j _ _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit
#print axioms RicciVerification.Grushin.Wu.roundPrototypeStripMap
#print axioms RicciVerification.Grushin.Wu.roundPrototypeStripMap_sourceToStrip
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_caps
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_L_caps_bend
#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit_cap
#print axioms RicciVerification.Grushin.Wu.sourceToStrip_join_cap
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_filled_cap_seam
#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit_filled_cap_seam
