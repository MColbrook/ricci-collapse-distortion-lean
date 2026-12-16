module

public import RicciVerification.GrushinRoundSolidSeedFamily

/-! Explicit, proved-compatible family data for continuity-preserving
refinement. These are GENERAL hypotheses, not axioms or claims that a
family exists. Both the actual continuous seed and the already constructed
actual limit are separately proved to satisfy every field. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 abbrev RoundSolidProfile := (x : CrossSpace) → ‖x‖≤1 → CrossSpace

 structure RoundSolidCoherent (F : RoundSolidFamily) (A : RoundSolidProfile) : Prop where
  parents : RoundSolidFamilyInParents F
  i_caps : ∀(x : CrossSpace) (hx : ‖x‖≤1) (top : Bool),
    F false (roundSolidCapPoint x hx top)=joinCrossHeight (A x hx) (if top then 7 else 0)
  l_caps : ∀(x : CrossSpace) (hx : ‖x‖≤1) (top : Bool),
    F true (roundSolidCapPoint x hx top)=lBend (joinCrossHeight (A x hx) (if top then 7 else 0))
  quarter : ∀(t : Fin 4) (x : CrossSpace) (hx : ‖x‖≤1),
    A (quarterCross t x) (by rw [quarterCross_norm];exact hx)=quarterCross t (A x hx)
  i_outer : ∀(q : roundSolidCylinder),‖crossCoordinates (q : UnitSpace)‖=1 →
    F false q=markedStraightAnnulusMap (q : UnitSpace)
  l_outer : ∀(q : roundSolidCylinder),‖crossCoordinates (q : UnitSpace)‖=1 →
    F true q=lMarkedRoundAnnulusMap (q : UnitSpace)

 theorem RoundSolidCoherent.profile_bound {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (x : CrossSpace) (hx : ‖x‖≤1) : crossGauge (A x hx)≤3 := by
  have hp := h.parents false (roundSolidCapPoint x hx false)
  change F false (roundSolidCapPoint x hx false)∈iBlock at hp
  rw [h.i_caps] at hp
  change A x hx 0∈Icc (-3 : ℝ) 3 ∧ A x hx 1∈Icc (-3 : ℝ) 3 ∧ (0 : ℝ)∈Icc (0 : ℝ) 7 at hp
  exact max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2.1)

 theorem RoundSolidCoherent.profile_outer {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (x : CrossSpace) (hx : ‖x‖≤1) (hr : ‖x‖=1) : A x hx=markedCrossMap x := by
  have hn : ‖crossCoordinates (roundSolidCapPoint x hx false : UnitSpace)‖=1 := by
    rw [roundSolidCapPoint_cross,hr]
  have he := h.i_outer (roundSolidCapPoint x hx false) hn
  rw [h.i_caps] at he
  change joinCrossHeight (A x hx) 0=joinCrossHeight (markedCrossMap x) (7*0) at he
  have hc := congrArg crossCoordinates he
  simpa only [crossCoordinates_joinCrossHeight] using hc

 theorem roundSolidSeed_coherent : RoundSolidCoherent roundSolidSeed (fun x _ => roundCapSeedProfile x) := by
  exact ⟨roundSolidSeed_parents,roundSolidSeed_I_caps,roundSolidSeed_L_caps,
    fun t x _ => roundCapSeedProfile_quarter t x,roundSolidSeed_I_outer,roundSolidSeed_L_outer⟩

 theorem roundSolidLimit_coherent : RoundSolidCoherent roundSolidLimit roundSolidCapProfile := by
  exact ⟨fun k q => roundSolidLimit_mem k q,roundSolidLimit_I_caps,roundSolidLimit_L_caps_bend,
    roundSolidCapProfile_quarter,roundSolidLimit_I_outer,roundSolidLimit_L_outer⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.RoundSolidProfile
#print axioms RicciVerification.Grushin.Wu.RoundSolidCoherent
#print axioms RicciVerification.Grushin.Wu.RoundSolidCoherent.mk
#print axioms RicciVerification.Grushin.Wu.RoundSolidCoherent.profile_bound
#print axioms RicciVerification.Grushin.Wu.RoundSolidCoherent.profile_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed_coherent
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_coherent
