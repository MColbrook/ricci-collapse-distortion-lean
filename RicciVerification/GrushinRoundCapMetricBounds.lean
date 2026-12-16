module

public import RicciVerification.GrushinRoundCapTwoBandBounds
public import RicciVerification.GrushinRoundCapFarBounds

/-! ALL-PAIRS squared Grushin-scale bounds for the ACTUAL filled cap.
The exact shared radial rescaling is source49/target7. A deliberately
nonoptimal absolute constant is explicit; both inputs may be zero.
No claim concerning the full three-dimensional Wu map is made here. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidCapProfile_ordered_base (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (horder : ‖y‖≤‖x‖) (houter : (1/49 : ℝ)≤‖x‖) :
    (dist x y)^2≤(10 : ℝ)^16*‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2 ∧
      ‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤(10 : ℝ)^16*(dist x y)^2 := by
  by_cases hfar : ‖y‖≤‖x‖/49
  · have hl := roundSolidCapProfile_far_lower x y hx hy hfar
    have hu := roundSolidCapProfile_far_upper x y hx hy hfar
    have hn := mul_nonneg (norm_nonneg x)
      (sq_nonneg (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)))
    constructor <;> nlinarith only [hl,hu,hn,sq_nonneg (dist x y)]
  · have hyl : (1/2401 : ℝ)≤‖y‖ := by linarith only [houter,lt_of_not_ge hfar]
    have hxl : (1/2401 : ℝ)≤‖x‖ := by linarith only [houter]
    have h := roundSolidCapProfile_two_band_bilateral x y hx hy hxl hyl
    have hf2 := pow_le_pow_left₀
      (dist_nonneg (x:=roundSolidCapProfile x hx) (y:=roundSolidCapProfile y hy)) h.1 2
    have hi2 := pow_le_pow_left₀ (dist_nonneg (x:=x) (y:=y)) h.2 2
    have hl := mul_le_mul_of_nonneg_right houter
      (sq_nonneg (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)))
    have hu := mul_le_mul_of_nonneg_right hx
      (sq_nonneg (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)))
    constructor <;> nlinarith only [hf2,hi2,hl,hu,sq_nonneg (dist x y),
      sq_nonneg (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))]

 theorem roundSolidCapProfile_ordered_at_depth (n : ℕ) (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (horder : ‖y‖≤‖x‖) (hr : (1/49 : ℝ)^(n+1)≤‖x‖) :
    (dist x y)^2≤(10 : ℝ)^16*‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2 ∧
      ‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤(10 : ℝ)^16*(dist x y)^2 := by
  induction n generalizing x y with
  | zero =>
      exact roundSolidCapProfile_ordered_base x y hx hy horder (by simpa only [zero_add,pow_one] using hr)
  | succ n ih =>
      by_cases hp : (1/49 : ℝ)≤‖x‖
      · exact roundSolidCapProfile_ordered_base x y hx hy horder hp
      · have hp' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hp
        have hyp : ‖y‖<(1/49 : ℝ) := lt_of_le_of_lt horder hp'
        have hxn : ‖(49 : ℝ) • x‖=49*‖x‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
        have hyn : ‖(49 : ℝ) • y‖=49*‖y‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
        have hm := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)≤49)
        have he : (49 : ℝ)*(1/49 : ℝ)^(n+2)=(1/49 : ℝ)^(n+1) := by
          rw [show n+2=(n+1)+1 by omega,pow_succ]
          ring
        rw [he] at hm
        have hr' : (1/49 : ℝ)^(n+1)≤‖(49 : ℝ) • x‖ := by rw [hxn];exact hm
        have ho : ‖(49 : ℝ) • y‖≤‖(49 : ℝ) • x‖ := by rw [hxn,hyn];linarith only [horder]
        have h := ih ((49 : ℝ) • x) ((49 : ℝ) • y)
          (roundSolidCap_scaled_norm x hp'.le) (roundSolidCap_scaled_norm y hyp.le) ho hr'
        simp only [hxn,crossSpace_dist_smul,abs_of_pos (by norm_num : (0 : ℝ)<49)] at h
        rw [roundSolidCapProfile_inner x hx hp',roundSolidCapProfile_inner y hy hyp,
          crossSpace_dist_smul,abs_of_pos (by norm_num : (0 : ℝ)<1/7)]
        constructor <;> nlinarith only [h.1,h.2]

 theorem roundSolidCapProfile_ordered_sq (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (horder : ‖y‖≤‖x‖) :
    (dist x y)^2≤(10 : ℝ)^16*‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2 ∧
      ‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤(10 : ℝ)^16*(dist x y)^2 := by
  by_cases hx0 : x=0
  · have hy0 : y=0 := by
      apply norm_eq_zero.mp
      rw [hx0,norm_zero] at horder
      exact le_antisymm horder (norm_nonneg y)
    subst x
    subst y
    norm_num [roundSolidCapProfile_zero]
  · have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<‖x‖ :=
      (tendsto_order.mp hp).2 _ (norm_pos_iff.mpr hx0)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
    exact roundSolidCapProfile_ordered_at_depth N x y hx hy horder (hN (N+1) (by omega)).le

 theorem roundSolidCapProfile_bilateral_sq (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    (dist x y)^2≤(10 : ℝ)^16*max ‖x‖ ‖y‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2 ∧
      max ‖x‖ ‖y‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤(10 : ℝ)^16*(dist x y)^2 := by
  rcases le_total ‖y‖ ‖x‖ with h|h
  · rw [max_eq_left h]
    exact roundSolidCapProfile_ordered_sq x y hx hy h
  · rw [max_eq_right h]
    have hi := roundSolidCapProfile_ordered_sq y x hy hx h
    simpa only [dist_comm y x,dist_comm (roundSolidCapProfile y hy) (roundSolidCapProfile x hx)] using hi

 theorem roundSolidCapProfile_injective (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (he : roundSolidCapProfile x hx=roundSolidCapProfile y hy) : x=y := by
  have h := (roundSolidCapProfile_bilateral_sq x y hx hy).1
  rw [he,dist_self] at h
  have hd : dist x y=0 := by nlinarith only [h,dist_nonneg (x:=x) (y:=y)]
  exact dist_eq_zero.mp hd

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_ordered_base
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_ordered_at_depth
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_ordered_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_bilateral_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_injective
