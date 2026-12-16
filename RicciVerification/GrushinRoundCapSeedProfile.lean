module

public import RicciVerification.GrushinRoundSolidAllChildren

/-! A genuinely continuous round-disk to square-disk initial profile.
It retains the original full pi/4 corner rotation and outer marking.
Unlike the finite annular radius formula, this seed vanishes continuously
at the center. This is preparatory data, not limit continuity. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundCapSeedProfile (x : CrossSpace) : CrossSpace :=
    (3*‖x‖/crossGauge (cornerRotation x)) • cornerRotation x

 theorem roundCapSeedProfile_zero : roundCapSeedProfile (0 : CrossSpace)=0 := by
  simp only [roundCapSeedProfile,norm_zero,mul_zero,zero_div,zero_smul]

 theorem roundCapSeedProfile_gauge (x : CrossSpace) : crossGauge (roundCapSeedProfile x)=3*‖x‖ := by
  by_cases hx : x=0
  · subst x
    rw [roundCapSeedProfile_zero]
    norm_num [crossGauge]
  · have hg : 0<crossGauge (cornerRotation x) := crossGauge_pos_of_norm_pos
      (by rw [cornerRotation_norm];exact norm_pos_iff.mpr hx)
    rw [roundCapSeedProfile,crossGauge_smul,abs_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hg.ne'

 theorem roundCapSeedProfile_norm (x : CrossSpace) : ‖roundCapSeedProfile x‖≤6*‖x‖ := by
  by_cases hx : x=0
  · subst x
    rw [roundCapSeedProfile_zero,norm_zero,mul_zero]
  · have hg : 0<crossGauge (cornerRotation x) := crossGauge_pos_of_norm_pos
      (by rw [cornerRotation_norm];exact norm_pos_iff.mpr hx)
    have hb := norm_le_two_crossGauge (cornerRotation x)
    rw [cornerRotation_norm] at hb
    have hc : 3*‖x‖/crossGauge (cornerRotation x)≤6 :=
      (div_le_iff₀ hg).mpr (by linarith only [hb])
    rw [roundCapSeedProfile,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),cornerRotation_norm]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg x)

 theorem roundCapSeedProfile_quarter (t : Fin 4) (x : CrossSpace) :
    roundCapSeedProfile (quarterCross t x)=quarterCross t (roundCapSeedProfile x) := by
  unfold roundCapSeedProfile
  rw [quarterCross_norm,cornerRotation_quarterCross,quarterCross_gauge,quarterCross_smul]

 theorem roundCapSeedProfile_outer (x : CrossSpace) (hx : ‖x‖=1) : roundCapSeedProfile x=markedCrossMap x := by
  unfold roundCapSeedProfile markedCrossMap roundToSquare
  rw [cornerRotation_norm,hx]
  norm_num [squareRadius]

 theorem continuous_roundCapSeedProfile : Continuous roundCapSeedProfile := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/6,by positivity,?_⟩
    intro y hy
    rw [roundCapSeedProfile_zero,dist_zero_right]
    have hy' : ‖y‖<ε/6 := by simpa only [dist_zero_right] using hy
    exact lt_of_le_of_lt (roundCapSeedProfile_norm y) (by linarith only [hy'])
  · have hg : 0<crossGauge (cornerRotation x) := crossGauge_pos_of_norm_pos
      (by rw [cornerRotation_norm];exact norm_pos_iff.mpr hx)
    have hr : Continuous cornerRotation := cornerRotationHomeomorph.continuous_toFun
    have hc0 : Continuous (fun y : CrossSpace => (3 : ℝ)*‖y‖) := continuous_const.mul continuous_norm
    have hc1 : Continuous (fun y : CrossSpace => crossGauge (cornerRotation y)) := continuous_crossGauge.comp hr
    unfold roundCapSeedProfile
    exact (hc0.continuousAt.div hc1.continuousAt hg.ne').smul hr.continuousAt

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCapSeedProfile
#print axioms RicciVerification.Grushin.Wu.roundCapSeedProfile_zero
#print axioms RicciVerification.Grushin.Wu.roundCapSeedProfile_gauge
#print axioms RicciVerification.Grushin.Wu.roundCapSeedProfile_norm
#print axioms RicciVerification.Grushin.Wu.roundCapSeedProfile_quarter
#print axioms RicciVerification.Grushin.Wu.roundCapSeedProfile_outer
#print axioms RicciVerification.Grushin.Wu.continuous_roundCapSeedProfile
