module

public import RicciVerification.GrushinCollarBounds
public import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso
public import TauCeti.Analysis.Normed.Module.Normalize.Lipschitz

/-! Explicit quantitative radial contraction profiles for physical core collars.
The profile fixes the complement of a prescribed outer radius and takes the
inner radius exactly to a no larger positive radius. The canonical radial
homeomorphism constructor is reused from Tau Ceti contributors(2026),
Apache2.0, pinned commit c7c4564a2d2b8569c6b0b754ab2de02515355909. -/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

structure CollarSqueezeData where
  target : ℝ
  inner : ℝ
  outer : ℝ
  target_pos : 0 < target
  target_le_inner : target ≤ inner
  inner_lt_outer : inner < outer

namespace CollarSqueezeData
variable (d : CollarSqueezeData)

def a : ℝ := d.target/d.inner
def b : ℝ := (d.outer-d.target)/(d.outer-d.inner)
def profile (t : ℝ) : ℝ := min t (max (d.a*t) (d.b*(t-d.outer)+d.outer))

theorem inner_pos : 0<d.inner := lt_of_lt_of_le d.target_pos d.target_le_inner
theorem outer_pos : 0<d.outer := d.inner_pos.trans d.inner_lt_outer
theorem a_pos : 0<d.a := div_pos d.target_pos d.inner_pos
theorem a_le_one : d.a ≤ 1 := (div_le_one d.inner_pos).mpr d.target_le_inner
theorem b_pos : 0<d.b := div_pos (by linarith [d.target_le_inner,d.inner_lt_outer]) (by linarith [d.inner_lt_outer])
theorem one_le_b : 1 ≤ d.b := (le_div_iff₀ (by linarith [d.inner_lt_outer])).mpr (by linarith [d.target_le_inner])

theorem profile_strictMono : StrictMono d.profile := by
  intro s t hst
  exact min_lt_min hst (max_lt_max (mul_lt_mul_of_pos_left hst d.a_pos)
    (by nlinarith [mul_pos d.b_pos (sub_pos.mpr hst)]))

theorem continuous_profile : Continuous d.profile := by unfold profile; fun_prop

theorem profile_of_nonpos {t : ℝ} (ht : t ≤ 0) : d.profile t=t := by
  apply min_eq_left
  apply le_max_of_le_left
  nlinarith [d.a_le_one]

theorem profile_of_outer_le {t : ℝ} (ht : d.outer ≤ t) : d.profile t=t := by
  apply min_eq_left
  apply le_max_of_le_right
  nlinarith [mul_nonneg (sub_nonneg.mpr d.one_le_b) (sub_nonneg.mpr ht)]

@[simp] theorem profile_zero : d.profile 0=0 := d.profile_of_nonpos le_rfl

theorem profile_inner : d.profile d.inner=d.target := by
  have ha : d.a*d.inner=d.target := div_mul_cancel₀ _ d.inner_pos.ne'
  have hb : d.b*(d.inner-d.outer)+d.outer=d.target := by
    dsimp [b]
    field_simp [show d.outer-d.inner≠0 by linarith [d.inner_lt_outer]]
    ring
  rw [profile,ha,hb,max_self,min_eq_right d.target_le_inner]

def orderIso : ℝ≃oℝ := d.profile_strictMono.orderIsoOfSurjective d.profile (by
  refine d.continuous_profile.surjective ?_ ?_
  · exact tendsto_id.congr' ((eventually_ge_atTop d.outer).mono fun t ht => (d.profile_of_outer_le ht).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot 0).mono fun t ht => (d.profile_of_nonpos ht).symm))

@[simp] theorem orderIso_apply (t : ℝ) : d.orderIso t=d.profile t := rfl

/-- Every affine branch has slope at least the positive inner scale. -/
theorem profile_increment_lower {s t : ℝ} (hst : s ≤ t) :
    d.a*(t-s)+d.profile s ≤ d.profile t := by
  have h₁ : d.a*(t-s)+s ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr d.a_le_one)]
  have h₂ : d.a*(t-s)+(d.b*(s-d.outer)+d.outer) ≤ d.b*(t-d.outer)+d.outer := by
    have hb : d.a ≤ d.b := d.a_le_one.trans d.one_le_b
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hb)]
  have hm : d.a*(t-s)+max (d.a*s) (d.b*(s-d.outer)+d.outer) ≤
      max (d.a*t) (d.b*(t-d.outer)+d.outer) := by
    rw [add_max]
    apply max_le_max
    · linarith
    · exact h₂
  simpa only [profile,add_min] using min_le_min h₁ hm

theorem profile_abs_lower (s t : ℝ) : d.a*|s-t| ≤ |d.profile s-d.profile t| := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [abs_sub_comm] using this t s (le_of_not_ge hst)
  have hp := d.profile_strictMono.monotone hst
  rw [abs_of_nonpos (sub_nonpos.mpr hst),abs_of_nonpos (sub_nonpos.mpr hp)]
  linarith [d.profile_increment_lower hst]

def upperConstant : ℝ := 1+d.a+d.b

theorem upperConstant_pos : 0<d.upperConstant := by dsimp [upperConstant]; linarith [d.a_pos,d.b_pos]

theorem profile_abs_upper (s t : ℝ) : |d.profile s-d.profile t| ≤ d.upperConstant*|s-t| := by
  have he₁ : |d.a*s-d.a*t|=d.a*|s-t| := by rw [←mul_sub,abs_mul,abs_of_pos d.a_pos]
  have he₂ : |(d.b*(s-d.outer)+d.outer)-(d.b*(t-d.outer)+d.outer)|=d.b*|s-t| := by
    rw [show (d.b*(s-d.outer)+d.outer)-(d.b*(t-d.outer)+d.outer)=d.b*(s-t) by ring,
      abs_mul,abs_of_pos d.b_pos]
  have hm := abs_max_sub_max_le_max (d.a*s) (d.b*(s-d.outer)+d.outer)
    (d.a*t) (d.b*(t-d.outer)+d.outer)
  rw [he₁,he₂] at hm
  have hb : |max (d.a*s) (d.b*(s-d.outer)+d.outer)-max (d.a*t) (d.b*(t-d.outer)+d.outer)| ≤
      (d.a+d.b)*|s-t| := by
    apply hm.trans
    apply max_le <;> nlinarith [abs_nonneg (s-t),d.a_pos,d.b_pos]
  have hn := abs_min_sub_min_le_max s (max (d.a*s) (d.b*(s-d.outer)+d.outer))
    t (max (d.a*t) (d.b*(t-d.outer)+d.outer))
  apply hn.trans
  apply max_le
  · dsimp [upperConstant]
    nlinarith [abs_nonneg (s-t),d.a_pos,d.b_pos]
  · dsimp [upperConstant]
    nlinarith [abs_nonneg (s-t)]

def upperNN : ℝ≥0 := ⟨d.upperConstant,d.upperConstant_pos.le⟩
def inverseNN : ℝ≥0 := ⟨1/d.a,by positivity [d.a_pos]⟩

theorem profile_lipschitz : LipschitzWith d.upperNN d.profile :=
  LipschitzWith.of_dist_le_mul fun s t => d.profile_abs_upper s t

theorem inverse_lipschitz : LipschitzWith d.inverseNN d.orderIso.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := d.profile_abs_lower (d.orderIso.symm s) (d.orderIso.symm t)
  have hs : d.profile (d.orderIso.symm s)=s := d.orderIso.apply_symm_apply s
  have ht : d.profile (d.orderIso.symm t)=t := d.orderIso.apply_symm_apply t
  rw [hs,ht] at h
  have hb : |(d.orderIso.symm s : ℝ)-d.orderIso.symm t| ≤ |s-t|/d.a :=
    (le_div_iff₀ d.a_pos).mpr (by nlinarith)
  have hcoe : (d.inverseNN : ℝ)=1/d.a := rfl
  rw [hcoe]
  simpa only [Real.dist_eq,div_eq_mul_inv,one_mul,mul_comm] using hb

end CollarSqueezeData
end RicciVerification.Grushin.Wu
end
