module

public import RicciVerification.GrushinRoundSolidCapOperator

/-! Full filled-cap identities for the actual finite approximations.
Entry height is exactly zero in both prototypes. The I entry and exit
cross sections coincide, and its exit height has error at most7*7^-n.
These include radius zero; no continuity or cap coherence is assumed. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidApprox_cap_zero_height (n : ℕ) (k : Bool) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidApprox n k (roundSolidCapPoint x hx false) 2=0 := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
      rw [roundSolidApprox_succ]
      by_cases hr : (1/49 : ℝ)≤‖x‖
      · rw [roundSolidRefine_cap_zero_leaf _ k x hx hr]
        rfl
      · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
        rw [roundSolidRefine_cap_zero_inner _ k x hx hr']
        change roundSolidApprox n false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr'.le) false) 2/7=0
        rw [ih]
        norm_num

 theorem roundSolidApprox_cap_zero_prototypes (n : ℕ) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidApprox n true (roundSolidCapPoint x hx false)=
      roundSolidApprox n false (roundSolidCapPoint x hx false) := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [roundSolidApprox_succ,roundSolidApprox_succ]
      by_cases hr : (1/49 : ℝ)≤‖x‖
      · rw [roundSolidRefine_cap_zero_leaf _ true x hx hr,roundSolidRefine_cap_zero_leaf _ false x hx hr]
      · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
        rw [roundSolidRefine_cap_zero_inner _ true x hx hr',roundSolidRefine_cap_zero_inner _ false x hx hr']

 theorem roundSolidApprox_I_caps_cross (n : ℕ) (x : CrossSpace) (hx : ‖x‖≤1) :
    crossCoordinates (roundSolidApprox n false (roundSolidCapPoint x hx false))=
      crossCoordinates (roundSolidApprox n false (roundSolidCapPoint x hx true)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [roundSolidApprox_succ,roundSolidApprox_succ]
      by_cases hr : (1/49 : ℝ)≤‖x‖
      · rw [roundSolidRefine_cap_zero_leaf _ false x hx hr,roundSolidRefine_I_cap_one_leaf _ x hx hr,
          crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight]
      · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
        let y := (49 : ℝ) • x
        have hy : ‖y‖≤1 := roundSolidCap_scaled_norm x hr'.le
        have h0 := congrArg (fun v : CrossSpace => v 0) (ih y hy)
        have h1 := congrArg (fun v : CrossSpace => v 1) (ih y hy)
        change roundSolidApprox n false (roundSolidCapPoint y hy false) 0=
          roundSolidApprox n false (roundSolidCapPoint y hy true) 0 at h0
        change roundSolidApprox n false (roundSolidCapPoint y hy false) 1=
          roundSolidApprox n false (roundSolidCapPoint y hy true) 1 at h1
        rw [roundSolidRefine_cap_zero_inner _ false x hx hr',roundSolidRefine_cap_one_inner _ false x hx hr']
        simp only [Bool.false_eq_true,ite_false]
        ext r
        fin_cases r
        · change roundSolidApprox n false (roundSolidCapPoint y hy false) 0/7=
            roundSolidApprox n false (roundSolidCapPoint y hy true) 0/7
          rw [h0]
        · change roundSolidApprox n false (roundSolidCapPoint y hy false) 1/7=
            roundSolidApprox n false (roundSolidCapPoint y hy true) 1/7
          rw [h1]

 theorem roundSolidApprox_I_cap_one_height_error (n : ℕ) (x : CrossSpace) (hx : ‖x‖≤1) :
    |roundSolidApprox n false (roundSolidCapPoint x hx true) 2-7|≤7*(1/7 : ℝ)^n := by
  induction n generalizing x with
  | zero => norm_num [roundSolidApprox_zero]
  | succ n ih =>
      rw [roundSolidApprox_succ]
      by_cases hr : (1/49 : ℝ)≤‖x‖
      · rw [roundSolidRefine_I_cap_one_leaf _ x hx hr]
        change |(7 : ℝ)-7|≤7*(1/7 : ℝ)^(n+1)
        simp only [sub_self,abs_zero]
        positivity
      · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
        let y := (49 : ℝ) • x
        have hy : ‖y‖≤1 := roundSolidCap_scaled_norm x hr'.le
        have hi := ih y hy
        rw [roundSolidRefine_cap_one_inner _ false x hx hr']
        simp only [Bool.false_eq_true,ite_false]
        change |6+roundSolidApprox n false (roundSolidCapPoint y hy true) 2/7-7|≤7*(1/7 : ℝ)^(n+1)
        rw [show 6+roundSolidApprox n false (roundSolidCapPoint y hy true) 2/7-7=
          (roundSolidApprox n false (roundSolidCapPoint y hy true) 2-7)/7 by ring,abs_div,
          abs_of_pos (by norm_num : (0 : ℝ)<7),pow_succ]
        nlinarith only [hi]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_cap_zero_height
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_cap_zero_prototypes
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_I_caps_cross
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_I_cap_one_height_error
