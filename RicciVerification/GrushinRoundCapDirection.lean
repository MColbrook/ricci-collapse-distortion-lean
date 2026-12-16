module

public import RicciVerification.GrushinRoundCapRadialBounds

/-! Angular identity of the ACTUAL filled cap. Gauge normalization is
invariant under positive scaling; the exact cap recursion therefore keeps
the printed pi/4 rotated ray at every depth, including the center. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def crossGaugeDirection (x : CrossSpace) : CrossSpace := (1/crossGauge x) • x

 theorem crossGaugeDirection_zero : crossGaugeDirection 0=0 := by
  simp [crossGaugeDirection]

 theorem crossGauge_eq_zero_iff (x : CrossSpace) : crossGauge x=0 ↔ x=0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    have hb := norm_le_two_crossGauge x
    rw [h] at hb
    linarith only [hb,norm_nonneg x]
  · intro h
    subst x
    norm_num [crossGauge]

 theorem crossGaugeDirection_smul_pos (c : ℝ) (hc : 0<c) (x : CrossSpace) :
    crossGaugeDirection (c • x)=crossGaugeDirection x := by
  by_cases hx : x=0
  · subst x
    simp
  · have hg : crossGauge x≠0 := (crossGauge_pos_of_norm_pos (norm_pos_iff.mpr hx)).ne'
    unfold crossGaugeDirection
    rw [crossGauge_smul,abs_of_pos hc,smul_smul]
    congr 1
    field_simp [hc.ne',hg]

 theorem crossGaugeDirection_reconstruct (x : CrossSpace) :
    crossGauge x • crossGaugeDirection x=x := by
  by_cases hx : x=0
  · subst x
    rw [crossGaugeDirection_zero,smul_zero]
  · have hg : crossGauge x≠0 := (crossGauge_pos_of_norm_pos (norm_pos_iff.mpr hx)).ne'
    unfold crossGaugeDirection
    rw [smul_smul]
    simp [hg]

 theorem crossGaugeDirection_norm_le (x : CrossSpace) : ‖crossGaugeDirection x‖≤2 := by
  by_cases hx : x=0
  · subst x
    simp [crossGaugeDirection_zero]
  · have hg := crossGauge_pos_of_norm_pos (norm_pos_iff.mpr hx)
    unfold crossGaugeDirection
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hg)]
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hg).mpr (norm_le_two_crossGauge x)

 theorem cornerRotation_zero : cornerRotation 0=0 := by
  apply norm_eq_zero.mp
  rw [cornerRotation_norm,norm_zero]

 theorem markedCrossMap_direction (x : CrossSpace) :
    crossGaugeDirection (markedCrossMap x)=crossGaugeDirection (cornerRotation x) := by
  by_cases hx : x=0
  · subst x
    simp [markedCrossMap,roundToSquare,cornerRotation_zero,crossGaugeDirection_zero]
  · have hp : 0<‖cornerRotation x‖ := by rw [cornerRotation_norm];exact norm_pos_iff.mpr hx
    exact crossGaugeDirection_smul_pos _
      (div_pos (squareRadius_pos (norm_nonneg _)) (crossGauge_pos_of_norm_pos hp)) _

 theorem roundSolidCapProfile_direction_at_depth (n : ℕ) (x : CrossSpace) (hx : ‖x‖≤1)
    (hr : (1/49 : ℝ)^(n+1)≤‖x‖) :
    crossGaugeDirection (roundSolidCapProfile x hx)=crossGaugeDirection (cornerRotation x) := by
  induction n generalizing x with
  | zero =>
      rw [roundSolidCapProfile_leaf x hx (by simpa only [zero_add,pow_one] using hr)]
      exact markedCrossMap_direction x
  | succ n ih =>
      by_cases hp : (1/49 : ℝ)≤‖x‖
      · rw [roundSolidCapProfile_leaf x hx hp]
        exact markedCrossMap_direction x
      · have hp' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hp
        have hn : ‖(49 : ℝ) • x‖=49*‖x‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
        have hm := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)≤49)
        have he : (49 : ℝ)*(1/49 : ℝ)^(n+2)=(1/49 : ℝ)^(n+1) := by
          rw [show n+2=(n+1)+1 by omega,pow_succ]
          ring
        rw [he] at hm
        have hr' : (1/49 : ℝ)^(n+1)≤‖(49 : ℝ) • x‖ := by rw [hn];exact hm
        rw [roundSolidCapProfile_inner x hx hp',crossGaugeDirection_smul_pos _ (by norm_num)]
        rw [ih _ (roundSolidCap_scaled_norm x hp'.le) hr',cornerRotation_smul]
        exact crossGaugeDirection_smul_pos _ (by norm_num) _

 theorem roundSolidCapProfile_direction (x : CrossSpace) (hx : ‖x‖≤1) :
    crossGaugeDirection (roundSolidCapProfile x hx)=crossGaugeDirection (cornerRotation x) := by
  by_cases hx0 : x=0
  · subst x
    rw [roundSolidCapProfile_zero,cornerRotation_zero]
  · have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<‖x‖ :=
      (tendsto_order.mp hp).2 _ (norm_pos_iff.mpr hx0)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
    exact roundSolidCapProfile_direction_at_depth N x hx (hN (N+1) (by omega)).le

 theorem roundSolidCapProfile_ray (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidCapProfile x hx=
      crossGauge (roundSolidCapProfile x hx) • crossGaugeDirection (cornerRotation x) := by
  rw [←roundSolidCapProfile_direction x hx,crossGaugeDirection_reconstruct]

 theorem roundSolidCapProfile_same_ray (c : ℝ) (hc : 0<c) (x : CrossSpace)
    (hx : ‖x‖≤1) (hcx : ‖c • x‖≤1) :
    roundSolidCapProfile (c • x) hcx=
      (crossGauge (roundSolidCapProfile (c • x) hcx)/crossGauge (roundSolidCapProfile x hx)) •
        roundSolidCapProfile x hx := by
  by_cases hx0 : x=0
  · subst x
    simp [roundSolidCapProfile_zero]
  · have ha : roundSolidCapProfile x hx≠0 := (roundSolidCapProfile_eq_zero_iff x hx).not.mpr hx0
    have hg : crossGauge (roundSolidCapProfile x hx)≠0 :=
      (crossGauge_pos_of_norm_pos (norm_pos_iff.mpr ha)).ne'
    calc
      roundSolidCapProfile (c • x) hcx=
          crossGauge (roundSolidCapProfile (c • x) hcx) • crossGaugeDirection (cornerRotation (c • x)) :=
        roundSolidCapProfile_ray (c • x) hcx
      _=crossGauge (roundSolidCapProfile (c • x) hcx) • crossGaugeDirection (cornerRotation x) := by
        rw [cornerRotation_smul,crossGaugeDirection_smul_pos c hc]
      _=(crossGauge (roundSolidCapProfile (c • x) hcx)/crossGauge (roundSolidCapProfile x hx)) •
          (crossGauge (roundSolidCapProfile x hx) • crossGaugeDirection (cornerRotation x)) := by
        rw [smul_smul,div_mul_cancel₀ _ hg]
      _=(crossGauge (roundSolidCapProfile (c • x) hcx)/crossGauge (roundSolidCapProfile x hx)) •
          roundSolidCapProfile x hx :=
        congrArg (fun v => (crossGauge (roundSolidCapProfile (c • x) hcx)/crossGauge (roundSolidCapProfile x hx)) • v)
          (roundSolidCapProfile_ray x hx).symm

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.crossGaugeDirection
#print axioms RicciVerification.Grushin.Wu.crossGaugeDirection_zero
#print axioms RicciVerification.Grushin.Wu.crossGauge_eq_zero_iff
#print axioms RicciVerification.Grushin.Wu.crossGaugeDirection_smul_pos
#print axioms RicciVerification.Grushin.Wu.crossGaugeDirection_reconstruct
#print axioms RicciVerification.Grushin.Wu.crossGaugeDirection_norm_le
#print axioms RicciVerification.Grushin.Wu.cornerRotation_zero
#print axioms RicciVerification.Grushin.Wu.markedCrossMap_direction
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_direction_at_depth
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_direction
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_ray
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_same_ray
