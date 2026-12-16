module

public import RicciVerification.GrushinPhysicalCoreSqueeze

/-! A nonsingular explicit formula for radial collar maps and joint parameter
continuity. The denominator is max(norm x,inner)>0, including x=0. This permits
actual height-dependent contractions which become the identity on the endcaps. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu.CollarSqueezeData
variable (d : CollarSqueezeData)

theorem a_mul_inner : d.a*d.inner=d.target := div_mul_cancel₀ _ d.inner_pos.ne'
theorem b_at_inner : d.b*(d.inner-d.outer)+d.outer=d.target := by
  dsimp [b]
  field_simp [show d.outer-d.inner≠0 by linarith [d.inner_lt_outer]]
  ring

theorem profile_of_le_inner {t : ℝ} (ht0 : 0 ≤ t) (hti : t ≤ d.inner) :
    d.profile t=d.a*t := by
  have hline : d.b*(t-d.outer)+d.outer ≤ d.a*t := by
    have hb : d.a ≤ d.b := d.a_le_one.trans d.one_le_b
    nlinarith [d.a_mul_inner,d.b_at_inner,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hti)]
  have ha : d.a*t ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr d.a_le_one) ht0]
  rw [profile,max_eq_left hline,min_eq_right ha]

theorem profile_of_inner_le_le_outer {t : ℝ} (hti : d.inner ≤ t) (hto : t ≤ d.outer) :
    d.profile t=d.b*(t-d.outer)+d.outer := by
  have hline : d.a*t ≤ d.b*(t-d.outer)+d.outer := by
    have hb : d.a ≤ d.b := d.a_le_one.trans d.one_le_b
    nlinarith [d.a_mul_inner,d.b_at_inner,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hti)]
  have hb : d.b*(t-d.outer)+d.outer ≤ t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr d.one_le_b) (sub_nonneg.mpr hto)]
  rw [profile,max_eq_right hline,min_eq_right hb]

def radialScale (t : ℝ) : ℝ := d.a+
  (d.b-d.a)*max (t-d.inner) 0/max t d.inner+
  (1-d.b)*max (t-d.outer) 0/max t d.inner

theorem profile_eq_radialScale_mul {t : ℝ} (ht : 0 ≤ t) : d.profile t=d.radialScale t*t := by
  by_cases hti : t ≤ d.inner
  · have hto : t ≤ d.outer := hti.trans d.inner_lt_outer.le
    rw [d.profile_of_le_inner ht hti,radialScale,max_eq_right hti,
      max_eq_right (sub_nonpos.mpr hti),max_eq_right (sub_nonpos.mpr hto)]
    simp
  · have hit : d.inner ≤ t := (lt_of_not_ge hti).le
    have htp : 0<t := d.inner_pos.trans_le hit
    by_cases hto : t ≤ d.outer
    · rw [d.profile_of_inner_le_le_outer hit hto,radialScale,max_eq_left hit,
        max_eq_left (sub_nonneg.mpr hit),max_eq_right (sub_nonpos.mpr hto)]
      field_simp [htp.ne']
      nlinarith [d.a_mul_inner,d.b_at_inner]
    · have hot : d.outer ≤ t := (lt_of_not_ge hto).le
      rw [d.profile_of_outer_le hot,radialScale,max_eq_left hit,
        max_eq_left (sub_nonneg.mpr hit),max_eq_left (sub_nonneg.mpr hot)]
      field_simp [htp.ne']
      nlinarith [d.a_mul_inner,d.b_at_inner]

theorem radialHomeomorph_eq_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    d.radialHomeomorph x=d.radialScale ‖x‖•x := by
  by_cases hx : x=0
  · subst x
    rw [d.radialHomeomorph_apply]
    simp
  · rw [d.radialHomeomorph_apply,d.profile_eq_radialScale_mul (norm_nonneg x),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Actual joint continuity for any continuous family of the explicit
collar coefficients; no inverse-continuity hypothesis is supplied. -/
theorem continuous_radial_family {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : T→CollarSqueezeData)
    (ha : Continuous (fun t => (D t).a)) (hb : Continuous (fun t => (D t).b))
    (hi : Continuous (fun t => (D t).inner)) (ho : Continuous (fun t => (D t).outer)) :
    Continuous (fun p : T×E => (D p.1).radialHomeomorph p.2) := by
  have hA : Continuous (fun p : T×E => (D p.1).a) := ha.comp continuous_fst
  have hB : Continuous (fun p : T×E => (D p.1).b) := hb.comp continuous_fst
  have hI : Continuous (fun p : T×E => (D p.1).inner) := hi.comp continuous_fst
  have hO : Continuous (fun p : T×E => (D p.1).outer) := ho.comp continuous_fst
  have hN : Continuous (fun p : T×E => ‖p.2‖) := continuous_norm.comp continuous_snd
  have hden : Continuous (fun p : T×E => max ‖p.2‖ (D p.1).inner) := hN.max hI
  have hne (p : T×E) : max ‖p.2‖ (D p.1).inner≠0 :=
    ne_of_gt ((D p.1).inner_pos.trans_le (le_max_right _ _))
  have hmaxI : Continuous (fun p : T×E => max (‖p.2‖-(D p.1).inner) 0) := (hN.sub hI).max continuous_const
  have hmaxO : Continuous (fun p : T×E => max (‖p.2‖-(D p.1).outer) 0) := (hN.sub hO).max continuous_const
  have hscale : Continuous (fun p : T×E => (D p.1).radialScale ‖p.2‖) :=
    (hA.add (((hB.sub hA).mul hmaxI).div hden hne)).add
      (((continuous_const.sub hB).mul hmaxO).div hden hne)
  have hf : (fun p : T×E => (D p.1).radialHomeomorph p.2)=
      (fun p : T×E => (D p.1).radialScale ‖p.2‖•p.2) := by
    funext p
    exact (D p.1).radialHomeomorph_eq_scale p.2
  rw [hf]
  exact hscale.smul continuous_snd

end RicciVerification.Grushin.Wu.CollarSqueezeData
end
