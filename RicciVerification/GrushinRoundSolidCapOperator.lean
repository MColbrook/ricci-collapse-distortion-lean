module

public import RicciVerification.GrushinRoundFiniteCapValues

/-! Actual operator equations on the full solid source caps. Leaf values
are the original marked charts. Recursive entry values use scale1/7 and
recursive exit values retain the actual original I/L affine offsets. No
coherence or continuity of the limiting filled caps is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidCap_scaled_norm (x : CrossSpace) (hr : ‖x‖≤1/49) : ‖(49 : ℝ) • x‖≤1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
  nlinarith only [hr]

 theorem roundSolidChildPreimage_cap_eq (x : CrossSpace) (hx : ‖x‖≤1) (hr : ‖x‖≤1/49) (top : Bool) :
    roundSolidChildPreimage (roundSolidCapPoint x hx top) (by rw [roundSolidCapPoint_cross];exact hr)=
      roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr) top := by
  apply Subtype.ext
  exact roundSolidChildPreimage_cap x hr top

 theorem roundSolidRefine_cap_zero_leaf (F : RoundSolidFamily) (k : Bool) (x : CrossSpace)
    (hx : ‖x‖≤1) (hr : (1/49 : ℝ)≤‖x‖) :
    roundSolidRefine F k (roundSolidCapPoint x hx false)=joinCrossHeight (markedCrossMap x) 0 := by
  rw [roundSolidRefine_leaf F k _ (by rw [roundSolidCapPoint_cross];exact hr)]
  exact roundPrototypeShell_cap_zero k x hr hx

 theorem roundSolidRefine_I_cap_one_leaf (F : RoundSolidFamily) (x : CrossSpace)
    (hx : ‖x‖≤1) (hr : (1/49 : ℝ)≤‖x‖) :
    roundSolidRefine F false (roundSolidCapPoint x hx true)=joinCrossHeight (markedCrossMap x) 7 := by
  rw [roundSolidRefine_leaf F false _ (by rw [roundSolidCapPoint_cross];exact hr)]
  exact roundPrototypeShell_I_cap_one x hr hx

 theorem roundSolidRefine_L_cap_one_leaf (F : RoundSolidFamily) (x : CrossSpace)
    (hx : ‖x‖≤1) (hr : (1/49 : ℝ)≤‖x‖) :
    roundSolidRefine F true (roundSolidCapPoint x hx true)=lBlockReflection (joinCrossHeight (markedCrossMap x) 0) := by
  rw [roundSolidRefine_leaf F true _ (by rw [roundSolidCapPoint_cross];exact hr)]
  exact roundPrototypeShell_L_cap_one x hr hx

 theorem roundSolidRefine_cap_zero_inner (F : RoundSolidFamily) (k : Bool) (x : CrossSpace)
    (hx : ‖x‖≤1) (hr : ‖x‖<(1/49 : ℝ)) :
    roundSolidRefine F k (roundSolidCapPoint x hx false)=
      stripPoint ((F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) false)) 0/7)
        ((F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) false)) 1/7)
        ((F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) false)) 2/7) := by
  rw [roundSolidRefine_inner F k _ (by rw [roundSolidCapPoint_cross];exact hr),roundSolidCapPoint_zero_cell]
  simp only [(roundPrototypeStraight_endpoints k).1,ite_true]
  rw [roundPrototypeChild_first_apply,roundSolidChildPreimage_cap_eq x hx hr.le]

 theorem roundSolidRefine_cap_one_inner (F : RoundSolidFamily) (k : Bool) (x : CrossSpace)
    (hx : ‖x‖≤1) (hr : ‖x‖<(1/49 : ℝ)) :
    roundSolidRefine F k (roundSolidCapPoint x hx true)=
      if k then
        stripPoint ((F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) true)) 0/7)
          (5/2+(F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) true)) 2/7)
          (7/2-(F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) true)) 1/7)
      else
        stripPoint ((F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) true)) 0/7)
          ((F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) true)) 1/7)
          (6+(F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) true)) 2/7) := by
  rw [roundSolidRefine_inner F k _ (by rw [roundSolidCapPoint_cross];exact hr),roundSolidCapPoint_one_cell]
  simp only [(roundPrototypeStraight_endpoints k).2,ite_true]
  rw [roundPrototypeChild_last_apply,roundSolidChildPreimage_cap_eq x hx hr.le]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCap_scaled_norm
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_cap_eq
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_cap_zero_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_I_cap_one_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_L_cap_one_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_cap_zero_inner
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_cap_one_inner
