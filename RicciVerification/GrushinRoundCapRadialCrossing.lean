module

public import RicciVerification.GrushinRoundCapAnnularPieces

/-! Controlled radial crossing at radius1/49 for the actual cap profile.
The auxiliary point is on the SAME ray as the inner point; both source
and target crossing distances are controlled by the original pair. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundCapThresholdPoint (y : CrossSpace) : CrossSpace := (1/(49*‖y‖) : ℝ) • y

 theorem roundCapThresholdPoint_norm (y : CrossSpace) (hy : 0<‖y‖) :
    ‖roundCapThresholdPoint y‖=(1/49 : ℝ) := by
  unfold roundCapThresholdPoint
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (by positivity))]
  field_simp [hy.ne']

 theorem roundCapThresholdPoint_distance (y : CrossSpace) (hy : 0<‖y‖)
    (hu : ‖y‖≤(1/49 : ℝ)) : dist y (roundCapThresholdPoint y)=(1/49 : ℝ)-‖y‖ := by
  have hc : (1 : ℝ)≤1/(49*‖y‖) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hu])
  have he : y-roundCapThresholdPoint y=(1-1/(49*‖y‖) : ℝ) • y := by
    unfold roundCapThresholdPoint
    rw [sub_smul,one_smul]
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hc)]
  field_simp [hy.ne']
  <;> ring

 theorem roundSolidCapProfile_small_gauge (y : CrossSpace) (hy : ‖y‖≤1)
    (hu : ‖y‖≤(1/49 : ℝ)) : crossGauge (roundSolidCapProfile y hy)≤(3/7 : ℝ) := by
  have h := (roundSolidCapProfile_gauge_sq y hy).2
  nlinarith only [h,hu,crossGauge_nonneg (roundSolidCapProfile y hy)]

 theorem roundSolidCapProfile_large_gauge (x : CrossSpace) (hx : ‖x‖≤1)
    (hl : (1/49 : ℝ)≤‖x‖) : (3/7 : ℝ)≤crossGauge (roundSolidCapProfile x hx) := by
  rw [roundSolidCapProfile_gauge_leaf x hx hl]
  unfold squareRadius
  linarith only [hl]

 theorem roundSolidCapProfile_threshold_ray (y : CrossSpace) (hy : 0<‖y‖) :
    roundSolidCapProfile (roundCapThresholdPoint y)
      (by rw [roundCapThresholdPoint_norm y hy];norm_num)=
      (3/7 : ℝ) • crossGaugeDirection (cornerRotation y) := by
  have hn := roundCapThresholdPoint_norm y hy
  have hd : crossGaugeDirection (cornerRotation (roundCapThresholdPoint y))=
      crossGaugeDirection (cornerRotation y) := by
    unfold roundCapThresholdPoint
    rw [cornerRotation_smul]
    exact crossGaugeDirection_smul_pos _ (by positivity) _
  rw [roundSolidCapProfile_ray,roundSolidCapProfile_gauge_leaf _ _ (by rw [hn]),hn,hd]
  norm_num [squareRadius]

 theorem roundSolidCapProfile_crossing_source (x y : CrossSpace) (hy : 0<‖y‖)
    (hu : ‖y‖≤(1/49 : ℝ)) (hl : (1/49 : ℝ)≤‖x‖) :
    dist y (roundCapThresholdPoint y)≤dist x y ∧
      dist x (roundCapThresholdPoint y)≤2*dist x y := by
  have hnorm : ‖x‖-‖y‖≤dist x y := by
    have h := norm_sub_norm_le x y
    rwa [←dist_eq_norm] at h
  have hfirst : dist y (roundCapThresholdPoint y)≤dist x y := by
    rw [roundCapThresholdPoint_distance y hy hu]
    linarith only [hl,hnorm]
  exact ⟨hfirst,(dist_triangle x y (roundCapThresholdPoint y)).trans (by linarith only [hfirst])⟩

 theorem roundSolidCapProfile_crossing_target (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hyl : 0<‖y‖) (hyu : ‖y‖≤(1/49 : ℝ)) (hxl : (1/49 : ℝ)≤‖x‖) :
    dist (roundSolidCapProfile y hy)
      (roundSolidCapProfile (roundCapThresholdPoint y) (by rw [roundCapThresholdPoint_norm y hyl];norm_num))≤
      2*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := by
  have hgy := roundSolidCapProfile_small_gauge y hy hyu
  have hgx := roundSolidCapProfile_large_gauge x hx hxl
  have hd := crossGauge_difference_le_dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)
  have hgdiff : crossGauge (roundSolidCapProfile x hx)-crossGauge (roundSolidCapProfile y hy)≤
      dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := (le_abs_self _).trans hd
  have he : dist (roundSolidCapProfile y hy)
      (roundSolidCapProfile (roundCapThresholdPoint y) (by rw [roundCapThresholdPoint_norm y hyl];norm_num))=
      ((3/7 : ℝ)-crossGauge (roundSolidCapProfile y hy))*‖crossGaugeDirection (cornerRotation y)‖ := by
    calc
      _=dist (crossGauge (roundSolidCapProfile y hy) • crossGaugeDirection (cornerRotation y))
          ((3/7 : ℝ) • crossGaugeDirection (cornerRotation y)) :=
        congrArg₂ dist (roundSolidCapProfile_ray y hy) (roundSolidCapProfile_threshold_ray y hyl)
      _=_ := by
        rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hgy)]
        ring
  have hm := mul_le_mul_of_nonneg_left (crossGaugeDirection_norm_le (cornerRotation y)) (sub_nonneg.mpr hgy)
  rw [he]
  nlinarith only [hm,hgx,hgdiff]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCapThresholdPoint
#print axioms RicciVerification.Grushin.Wu.roundCapThresholdPoint_norm
#print axioms RicciVerification.Grushin.Wu.roundCapThresholdPoint_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_small_gauge
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_large_gauge
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_threshold_ray
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_crossing_source
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_crossing_target
