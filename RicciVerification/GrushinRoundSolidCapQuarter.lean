module

public import RicciVerification.GrushinRoundSolidCapLimit

/-! Quarter equivariance is proved ONLY for the full filled cap profile,
not for the asymmetric finite I shell. The actual refinement equations
and marked cap chart imply it by induction and genuine limit passage.
The profile sends the cap center to the actual origin. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem quarterInput_smul (t : Fin 4) (c : ℝ) (q : UnitSpace) :
    quarterInput t (c • q)=c • quarterInput t q := by
  ext k
  fin_cases t <;> fin_cases k <;> norm_num [quarterInput,quarterX,quarterY] <;> ring

 theorem quarterInput_zero (t : Fin 4) : quarterInput t (0 : UnitSpace)=0 := by
  simpa only [zero_smul] using quarterInput_smul t 0 (0 : UnitSpace)

 theorem quarterRoundSolidHomeomorph_cap (t : Fin 4) (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    quarterRoundSolidHomeomorph t (roundSolidCapPoint x hx top)=
      roundSolidCapPoint (quarterCross t x) (by rw [quarterCross_norm];exact hx) top := by
  apply Subtype.ext
  rw [quarterRoundSolidHomeomorph_apply,roundSolidCapPoint_apply,roundSolidCapPoint_apply,
    quarterInput_joinCrossHeight]

 theorem roundSolidRefine_cap_zero_inner_smul (F : RoundSolidFamily) (k : Bool) (x : CrossSpace)
    (hx : ‖x‖≤1) (hr : ‖x‖<(1/49 : ℝ)) :
    roundSolidRefine F k (roundSolidCapPoint x hx false)=
      (1/7 : ℝ) • F false (roundSolidCapPoint ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) false) := by
  rw [roundSolidRefine_cap_zero_inner _ k x hx hr]
  ext r
  fin_cases r <;> norm_num [stripPoint] <;> ring

 theorem roundSolidApprox_I_cap_zero_quarter (n : ℕ) (t : Fin 4) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidApprox n false (roundSolidCapPoint (quarterCross t x) (by rw [quarterCross_norm];exact hx) false)=
      quarterInput t (roundSolidApprox n false (roundSolidCapPoint x hx false)) := by
  induction n generalizing x with
  | zero => simpa only [roundSolidApprox_zero] using (quarterInput_zero t).symm
  | succ n ih =>
      rw [roundSolidApprox_succ,roundSolidApprox_succ]
      by_cases hr : (1/49 : ℝ)≤‖x‖
      · have hq : (1/49 : ℝ)≤‖quarterCross t x‖ := by rw [quarterCross_norm];exact hr
        rw [roundSolidRefine_cap_zero_leaf _ false _ _ hq,roundSolidRefine_cap_zero_leaf _ false x hx hr,
          markedCrossMap_quarterCross,quarterInput_joinCrossHeight]
      · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
        have hq : ‖quarterCross t x‖<(1/49 : ℝ) := by rw [quarterCross_norm];exact hr'
        rw [roundSolidRefine_cap_zero_inner_smul _ false _ _ hq,roundSolidRefine_cap_zero_inner_smul _ false x hx hr']
        simp only [← quarterCross_smul]
        rw [ih ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr'.le),quarterInput_smul]

 theorem roundSolidLimit_I_cap_zero_quarter (t : Fin 4) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit false (roundSolidCapPoint (quarterCross t x) (by rw [quarterCross_norm];exact hx) false)=
      quarterInput t (roundSolidLimit false (roundSolidCapPoint x hx false)) := by
  have ht := roundSolidLimit_tendsto false
    (roundSolidCapPoint (quarterCross t x) (by rw [quarterCross_norm];exact hx) false)
  have hs := ((continuous_quarterInput t).tendsto _).comp
    (roundSolidLimit_tendsto false (roundSolidCapPoint x hx false))
  have he : (fun n : ℕ => roundSolidApprox n false
      (roundSolidCapPoint (quarterCross t x) (by rw [quarterCross_norm];exact hx) false))=
      fun n => quarterInput t (roundSolidApprox n false (roundSolidCapPoint x hx false)) :=
    funext (fun n => roundSolidApprox_I_cap_zero_quarter n t x hx)
  rw [he] at ht
  exact tendsto_nhds_unique ht hs

 theorem roundSolidCapProfile_quarter (t : Fin 4) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidCapProfile (quarterCross t x) (by rw [quarterCross_norm];exact hx)=
      quarterCross t (roundSolidCapProfile x hx) := by
  unfold roundSolidCapProfile
  rw [roundSolidLimit_I_cap_zero_quarter,crossCoordinates_quarterInput]

 theorem roundSolidCapProfile_zero : roundSolidCapProfile (0 : CrossSpace) (by simp)=0 := by
  have hq : quarterCross (2 : Fin 4) (0 : CrossSpace)=0 := by
    ext r
    fin_cases r <;> norm_num [quarterCross,quarterX,quarterY]
  have h := roundSolidCapProfile_quarter (2 : Fin 4) (0 : CrossSpace) (by simp)
  simp only [hq] at h
  ext r
  fin_cases r
  · have hc := congrArg (fun v : CrossSpace => v 0) h
    change roundSolidCapProfile (0 : CrossSpace) (by simp) 0= -roundSolidCapProfile (0 : CrossSpace) (by simp) 0 at hc
    change roundSolidCapProfile (0 : CrossSpace) (by simp) 0=0
    linarith only [hc]
  · have hc := congrArg (fun v : CrossSpace => v 1) h
    change roundSolidCapProfile (0 : CrossSpace) (by simp) 1= -roundSolidCapProfile (0 : CrossSpace) (by simp) 1 at hc
    change roundSolidCapProfile (0 : CrossSpace) (by simp) 1=0
    linarith only [hc]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterInput_smul
#print axioms RicciVerification.Grushin.Wu.quarterInput_zero
#print axioms RicciVerification.Grushin.Wu.quarterRoundSolidHomeomorph_cap
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_cap_zero_inner_smul
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_I_cap_zero_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_cap_zero_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_zero
