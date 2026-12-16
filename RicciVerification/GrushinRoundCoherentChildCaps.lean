module

public import RicciVerification.GrushinRoundSolidCoherentFamily

/-! Generic child maps for EXPLICIT coherent families. Full filled-cap
seams and overlap consistency are proved from their fields; the actual
limit's special compatibility is not substituted as a hypothesis about
arbitrary families. Continuity of a child map requires continuous input. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 def roundSolidFamilyChild (F : RoundSolidFamily) (k : Bool) (j : Fin 49) (q : roundSolidCylinder) : UnitSpace :=
    roundPrototypeChild k j (if roundPrototypeStraight k j then
      quarterInput (roundPrototypeTwist k j) (F false q)
     else F true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q))

 theorem roundSolidFamilyChild_actualLimit (k : Bool) (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidFamilyChild roundSolidLimit k j q=roundSolidChildLimit k j q := rfl

 theorem roundSolidFamilyChild_cap {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j : Fin 49) (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidFamilyChild F k j (roundSolidCapPoint x hx top)=
      roundPrototypeStripMap k j (sourceToStrip j (joinCrossHeight (A x hx) (if top then 7 else 0))) := by
  rw [roundPrototypeStripMap_sourceToStrip]
  unfold roundSolidFamilyChild
  by_cases hs : roundPrototypeStraight k j
  · rw [if_pos hs,if_pos hs,h.i_caps]
  · rw [if_neg hs,if_neg hs,quarterRoundSolidHomeomorph_cap,h.l_caps,h.quarter,quarterInput_joinCrossHeight]

 theorem roundSolidFamilyChild_filled_cap_seam {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j : Fin 48) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidFamilyChild F k j.castSucc (roundSolidCapPoint x hx true)=
      roundSolidFamilyChild F k j.succ (roundSolidCapPoint x hx false) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [roundSolidFamilyChild_cap h,roundSolidFamilyChild_cap h,sourceToStrip_join_cap,sourceToStrip_join_cap]
  change roundPrototypeStripMap k j.castSucc (stripPoint (A x hx 0/7) (A x hx 1/7) ((j.val : ℝ)+1))=
    roundPrototypeStripMap k j.succ (stripPoint (A x hx 0/7) (A x hx 1/7) ((j.succ.val : ℝ)+0))
  rw [ht,add_zero]
  cases k
  · exact iStripMap_whole_seam j _ _
  · exact lStripMap_whole_seam j _ _

 theorem roundSolidFamilyChild_adjacent_caps {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (i : Fin 48) (q p : roundSolidCylinder)
    (hc : crossCoordinates (q : UnitSpace)=crossCoordinates (p : UnitSpace))
    (hq : (q : UnitSpace) 2=1) (hp : (p : UnitSpace) 2=0) :
    roundSolidFamilyChild F k i.castSucc q=roundSolidFamilyChild F k i.succ p := by
  have eq := roundSolidCylinder_eq_cap q true hq
  have ep : p=roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 false := by
    apply Subtype.ext
    rw [roundSolidCapPoint_apply]
    change (p : UnitSpace)=joinCrossHeight (crossCoordinates (q : UnitSpace)) 0
    calc
      _ = joinCrossHeight (crossCoordinates (p : UnitSpace)) ((p : UnitSpace) 2) :=
        (joinCrossHeight_crossCoordinates (p : UnitSpace)).symm
      _ = _ := by rw [← hc,hp]
  calc
    _ = roundSolidFamilyChild F k i.castSucc (roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 true) :=
      congrArg (roundSolidFamilyChild F k i.castSucc) eq
    _ = roundSolidFamilyChild F k i.succ (roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 false) :=
      roundSolidFamilyChild_filled_cap_seam h k i _ _
    _ = _ := congrArg (roundSolidFamilyChild F k i.succ) ep.symm

 theorem roundSolidFamilyChild_consistent {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j l : Fin 49) (q p : roundSolidCylinder)
    (he : roundSolidSourceChild j q=roundSolidSourceChild l p) :
    roundSolidFamilyChild F k j q=roundSolidFamilyChild F k l p := by
  have hc := roundSolidSourceChild_overlap_cross j l q p he
  have hh := roundSolidSourceChild_overlap_height j l q p he
  rcases roundSolidCell_overlap j l ((q : UnitSpace) 2) ((p : UnitSpace) 2) q.property.2 p.property.2 hh with hsame | hnext | hprev
  · subst l
    have hqp := roundSolidSourceChild_injective j he
    rw [hqp]
  · rcases hnext with ⟨i,rfl,rfl,hq,hp⟩
    exact roundSolidFamilyChild_adjacent_caps h k i q p hc hq hp
  · rcases hprev with ⟨i,rfl,rfl,hq,hp⟩
    exact (roundSolidFamilyChild_adjacent_caps h k i p q hc.symm hp hq).symm

 theorem roundSolidFamilyChild_outer {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidFamilyChild F k j q=roundPrototypeChild k j
      (if roundPrototypeStraight k j then quarterInput (roundPrototypeTwist k j) (markedStraightAnnulusMap (q : UnitSpace))
       else lMarkedRoundAnnulusMap (quarterInput (roundPrototypeTwist k j) (q : UnitSpace))) := by
  unfold roundSolidFamilyChild
  by_cases hs : roundPrototypeStraight k j
  · rw [if_pos hs,if_pos hs,h.i_outer q hq]
  · have hq' : ‖crossCoordinates (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q : UnitSpace)‖=1 := by
      rw [quarterRoundSolidHomeomorph_cross_norm,hq]
    rw [if_neg hs,if_neg hs,h.l_outer _ hq',quarterRoundSolidHomeomorph_apply]

 theorem continuous_roundSolidFamilyChild (F : RoundSolidFamily) (hc : ∀k : Bool,Continuous (F k))
    (k : Bool) (j : Fin 49) : Continuous (roundSolidFamilyChild F k j) := by
  have hs : Continuous (roundPrototypeChild k j) := by
    cases k
    · exact (iSimilarityHomeomorph j).continuous_toFun
    · exact (lSimilarityHomeomorph j).continuous_toFun
  unfold roundSolidFamilyChild
  by_cases hstraight : roundPrototypeStraight k j
  · simp only [if_pos hstraight]
    exact hs.comp ((continuous_quarterInput _).comp (hc false))
  · simp only [if_neg hstraight]
    exact hs.comp ((hc true).comp (quarterRoundSolidHomeomorph _).continuous_toFun)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_actualLimit
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_cap
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_filled_cap_seam
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_adjacent_caps
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_consistent
#print axioms RicciVerification.Grushin.Wu.roundSolidFamilyChild_outer
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidFamilyChild
