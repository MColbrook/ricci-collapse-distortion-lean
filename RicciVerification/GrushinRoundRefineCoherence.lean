module

public import RicciVerification.GrushinRoundCoherentChildEquations

/-! Refinement preserves every EXPLICIT cap/outer/parent compatibility
field. Its new filled profile is the actual marked cap on the annular
leaf and the scaled old profile inside. Continuity preservation is a
separate finite closed-pasting proof; it is not assumed here. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable
attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 def roundSolidRefinedProfile (A : RoundSolidProfile) : RoundSolidProfile := fun x _ =>
    if hr : (1/49 : ℝ)≤‖x‖ then markedCrossMap x
    else (1/7 : ℝ) • A ((49 : ℝ) • x) (roundSolidCap_scaled_norm x (lt_of_not_ge hr).le)

 theorem roundSolidRefine_coherent_cap_zero {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (k : Bool) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidRefine F k (roundSolidCapPoint x hx false)=joinCrossHeight (roundSolidRefinedProfile A x hx) 0 := by
  unfold roundSolidRefinedProfile
  by_cases hr : (1/49 : ℝ)≤‖x‖
  · rw [dif_pos hr,roundSolidRefine_cap_zero_leaf _ k x hx hr]
  · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
    rw [dif_neg hr,roundSolidRefine_cap_zero_inner _ k x hx hr',h.i_caps]
    ext r
    fin_cases r <;> norm_num [stripPoint,joinCrossHeight] <;> ring

 theorem roundSolidRefine_coherent_I_cap_one {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidRefine F false (roundSolidCapPoint x hx true)=joinCrossHeight (roundSolidRefinedProfile A x hx) 7 := by
  unfold roundSolidRefinedProfile
  by_cases hr : (1/49 : ℝ)≤‖x‖
  · rw [dif_pos hr,roundSolidRefine_I_cap_one_leaf _ x hx hr]
  · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
    rw [dif_neg hr,roundSolidRefine_cap_one_inner _ false x hx hr',h.i_caps]
    ext r
    fin_cases r <;> norm_num [stripPoint,joinCrossHeight] <;> ring

 theorem roundSolidRefine_coherent_L_caps {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidRefine F true (roundSolidCapPoint x hx top)=
      lBend (joinCrossHeight (roundSolidRefinedProfile A x hx) (if top then 7 else 0)) := by
  cases top
  · simpa only [Bool.false_eq_true,ite_false,lBend_joinCrossHeight_zero] using roundSolidRefine_coherent_cap_zero h true x hx
  · change roundSolidRefine F true (roundSolidCapPoint x hx true)=lBend (joinCrossHeight (roundSolidRefinedProfile A x hx) 7)
    rw [lBend_joinCrossHeight_seven]
    unfold roundSolidRefinedProfile
    by_cases hr : (1/49 : ℝ)≤‖x‖
    · rw [dif_pos hr,roundSolidRefine_L_cap_one_leaf _ x hx hr]
    · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
      rw [dif_neg hr,roundSolidRefine_cap_one_inner _ true x hx hr',h.i_caps]
      ext r
      fin_cases r <;> norm_num [stripPoint,joinCrossHeight,lBlockReflection] <;> ring

 theorem roundSolidRefinedProfile_quarter {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) (t : Fin 4) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidRefinedProfile A (quarterCross t x) (by rw [quarterCross_norm];exact hx)=
      quarterCross t (roundSolidRefinedProfile A x hx) := by
  by_cases hr : (1/49 : ℝ)≤‖x‖
  · have hq : (1/49 : ℝ)≤‖quarterCross t x‖ := by rw [quarterCross_norm];exact hr
    simp only [roundSolidRefinedProfile,dif_pos hr,dif_pos hq]
    exact markedCrossMap_quarterCross t x
  · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
    have hq : ¬(1/49 : ℝ)≤‖quarterCross t x‖ := by simpa only [quarterCross_norm] using hr
    simp only [roundSolidRefinedProfile,dif_neg hr,dif_neg hq]
    have he := h.quarter t ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr'.le)
    have hs : A ((49 : ℝ) • quarterCross t x) (roundSolidCap_scaled_norm _ (lt_of_not_ge hq).le)=
        quarterCross t (A ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr'.le)) := by
      simpa only [quarterCross_smul] using he
    rw [hs,quarterCross_smul]

 theorem roundSolidRefinedProfile_outer (A : RoundSolidProfile) (x : CrossSpace) (hx : ‖x‖≤1) (hr : ‖x‖=1) :
    roundSolidRefinedProfile A x hx=markedCrossMap x := by
  unfold roundSolidRefinedProfile
  rw [dif_pos (by rw [hr];norm_num)]

 theorem roundSolidRefine_I_outer (F : RoundSolidFamily) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidRefine F false q=markedStraightAnnulusMap (q : UnitSpace) := by
  have hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ := by rw [hq];norm_num
  rw [roundSolidRefine_leaf F false q hr]
  change (iFiniteRoundShellHomeomorph (roundSolidAsAnnulus q hr) : UnitSpace)=_
  exact iFiniteRoundShellHomeomorph_outer _ hq

 theorem roundSolidRefine_L_outer (F : RoundSolidFamily) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidRefine F true q=lMarkedRoundAnnulusMap (q : UnitSpace) := by
  have hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ := by rw [hq];norm_num
  rw [roundSolidRefine_leaf F true q hr]
  change (lFiniteRoundShellHomeomorph (roundSolidAsAnnulus q hr) : UnitSpace)=_
  exact lFiniteRoundShellHomeomorph_outer _ hq

 theorem roundSolidRefine_coherent {F : RoundSolidFamily} {A : RoundSolidProfile}
    (h : RoundSolidCoherent F A) : RoundSolidCoherent (roundSolidRefine F) (roundSolidRefinedProfile A) := by
  refine ⟨roundSolidRefine_mem h.parents,?_,roundSolidRefine_coherent_L_caps h,
    roundSolidRefinedProfile_quarter h,roundSolidRefine_I_outer F,roundSolidRefine_L_outer F⟩
  intro x hx top
  cases top
  · exact roundSolidRefine_coherent_cap_zero h false x hx
  · exact roundSolidRefine_coherent_I_cap_one h x hx

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidRefinedProfile
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_coherent_cap_zero
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_coherent_I_cap_one
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_coherent_L_caps
#print axioms RicciVerification.Grushin.Wu.roundSolidRefinedProfile_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidRefinedProfile_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_I_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_L_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_coherent
