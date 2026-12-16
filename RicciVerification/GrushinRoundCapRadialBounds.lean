module

public import RicciVerification.GrushinRoundUnboundedExtension

/-! Quantitative square-root radial scale of the ACTUAL filled cap
profile. Exact refinement and original finite marked values give squared
bounds without numerical approximation. The conclusion concerns distance
from the cap center, not injectivity or all-pairs Grushin metric bounds. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidCapProfile_fixed (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidCapProfile x hx=roundSolidRefinedProfile roundSolidCapProfile x hx := by
  have h := congrArg crossCoordinates (roundSolidLimit_fixed false (roundSolidCapPoint x hx false))
  change crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx false))=
    crossCoordinates (roundSolidRefine roundSolidLimit false (roundSolidCapPoint x hx false)) at h
  rw [roundSolidLimit_I_cap_zero,roundSolidRefine_coherent_cap_zero roundSolidLimit_coherent false x hx] at h
  simpa only [crossCoordinates_joinCrossHeight] using h

 theorem roundSolidCapProfile_leaf (x : CrossSpace) (hx : ‖x‖≤1) (hr : (1/49 : ℝ)≤‖x‖) :
    roundSolidCapProfile x hx=markedCrossMap x := by
  rw [roundSolidCapProfile_fixed x hx]
  unfold roundSolidRefinedProfile
  rw [dif_pos hr]

 theorem roundSolidCapProfile_inner (x : CrossSpace) (hx : ‖x‖≤1) (hr : ‖x‖<(1/49 : ℝ)) :
    roundSolidCapProfile x hx=(1/7 : ℝ) • roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le) := by
  rw [roundSolidCapProfile_fixed x hx]
  unfold roundSolidRefinedProfile
  rw [dif_neg (not_le_of_gt hr)]

 theorem roundSolidCapProfile_gauge_leaf (x : CrossSpace) (hx : ‖x‖≤1) (hr : (1/49 : ℝ)≤‖x‖) :
    crossGauge (roundSolidCapProfile x hx)=squareRadius ‖x‖ := by
  rw [roundSolidCapProfile_leaf x hx hr]
  change crossGauge (roundToSquare (cornerRotation x))=squareRadius ‖x‖
  rw [roundToSquare_gauge (by rw [cornerRotation_norm];linarith only [hr]),cornerRotation_norm]

 theorem roundSolidCapProfile_gauge_inner (x : CrossSpace) (hx : ‖x‖≤1) (hr : ‖x‖<(1/49 : ℝ)) :
    crossGauge (roundSolidCapProfile x hx)=
      crossGauge (roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr.le))/7 := by
  rw [roundSolidCapProfile_inner x hx hr,crossGauge_smul,abs_of_pos (by norm_num : (0 : ℝ)<1/7)]
  ring

 theorem roundSolidCapProfile_gauge_sq_leaf (x : CrossSpace) (hx : ‖x‖≤1) (hr : (1/49 : ℝ)≤‖x‖) :
    ‖x‖≤(crossGauge (roundSolidCapProfile x hx))^2 ∧
      (crossGauge (roundSolidCapProfile x hx))^2≤9*‖x‖ := by
  rw [roundSolidCapProfile_gauge_leaf x hx hr]
  unfold squareRadius
  have hsq := sq_nonneg (21*‖x‖-3)
  have hp : 0≤(49*‖x‖-1)*(1-‖x‖) := mul_nonneg (by linarith only [hr]) (sub_nonneg.mpr hx)
  constructor
  · nlinarith only [hsq,norm_nonneg x]
  · nlinarith only [hp]

 theorem roundSolidCapProfile_gauge_sq_at_depth (n : ℕ) (x : CrossSpace) (hx : ‖x‖≤1)
    (hr : (1/49 : ℝ)^(n+1)≤‖x‖) :
    ‖x‖≤(crossGauge (roundSolidCapProfile x hx))^2 ∧
      (crossGauge (roundSolidCapProfile x hx))^2≤9*‖x‖ := by
  induction n generalizing x with
  | zero =>
      apply roundSolidCapProfile_gauge_sq_leaf x hx
      simpa only [zero_add,pow_one] using hr
  | succ n ih =>
      by_cases hp : (1/49 : ℝ)≤‖x‖
      · exact roundSolidCapProfile_gauge_sq_leaf x hx hp
      · have hp' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hp
        have hn : ‖(49 : ℝ) • x‖=49*‖x‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
        have hm := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)≤49)
        have he : (49 : ℝ)*(1/49 : ℝ)^(n+2)=(1/49 : ℝ)^(n+1) := by
          rw [show n+2=(n+1)+1 by omega,pow_succ]
          ring
        rw [he] at hm
        have hr' : (1/49 : ℝ)^(n+1)≤‖(49 : ℝ) • x‖ := by rw [hn];exact hm
        have hi := ih ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hp'.le) hr'
        have hlo : 49*‖x‖≤(crossGauge (roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hp'.le)))^2 := by
          simpa only [hn] using hi.1
        have hhi : (crossGauge (roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hp'.le)))^2≤9*(49*‖x‖) := by
          simpa only [hn] using hi.2
        have hEq : (crossGauge (roundSolidCapProfile x hx))^2=
            (crossGauge (roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hp'.le)))^2/49 := by
          rw [roundSolidCapProfile_gauge_inner x hx hp',div_pow]
          norm_num
        constructor <;> rw [hEq] <;> linarith only [hlo,hhi]

 theorem roundSolidCapProfile_gauge_sq (x : CrossSpace) (hx : ‖x‖≤1) :
    ‖x‖≤(crossGauge (roundSolidCapProfile x hx))^2 ∧
      (crossGauge (roundSolidCapProfile x hx))^2≤9*‖x‖ := by
  by_cases hx0 : x=0
  · subst x
    norm_num [roundSolidCapProfile_zero,crossGauge]
  · have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<‖x‖ :=
      (tendsto_order.mp hp).2 _ (norm_pos_iff.mpr hx0)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
    exact roundSolidCapProfile_gauge_sq_at_depth N x hx (hN (N+1) (by omega)).le

 theorem roundSolidCapProfile_norm_sq (x : CrossSpace) (hx : ‖x‖≤1) :
    ‖x‖≤‖roundSolidCapProfile x hx‖^2 ∧ ‖roundSolidCapProfile x hx‖^2≤36*‖x‖ := by
  have hg := roundSolidCapProfile_gauge_sq x hx
  have hlo := pow_le_pow_left₀ (crossGauge_nonneg (roundSolidCapProfile x hx))
    (crossGauge_le_norm (roundSolidCapProfile x hx)) 2
  have hhi := pow_le_pow_left₀ (norm_nonneg (roundSolidCapProfile x hx))
    (norm_le_two_crossGauge (roundSolidCapProfile x hx)) 2
  constructor <;> nlinarith only [hg.1,hg.2,hlo,hhi]

 theorem roundSolidCapProfile_eq_zero_iff (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidCapProfile x hx=0 ↔ x=0 := by
  constructor
  · intro he
    have hl := (roundSolidCapProfile_norm_sq x hx).1
    have hn : ‖x‖≤0 := by simpa only [he,norm_zero,zero_pow (by decide : 2≠0)] using hl
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg x))
  · intro he
    subst x
    exact roundSolidCapProfile_zero

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_fixed
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_inner
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_gauge_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_gauge_inner
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_gauge_sq_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_gauge_sq_at_depth
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_gauge_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_norm_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_eq_zero_iff
