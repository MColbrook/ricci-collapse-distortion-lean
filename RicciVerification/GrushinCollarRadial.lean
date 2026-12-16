module

public import RicciVerification.GrushinCollarRadialProfile

/-! Genuine bilipschitz radial homeomorphisms from the explicit collar profile.
Reuses OrderIso.radialHomeomorph and the general radial Lipschitz theorem
of the pinned Tau Ceti contributors(2026,Apache2.0). Both forward and inverse
bounds are proved, including the origin and the identity target-radius case. -/
@[expose] public section
noncomputable section
open Set Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu.CollarSqueezeData
variable (d : CollarSqueezeData)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialHomeomorph : E≃ₜE := d.orderIso.radialHomeomorph (by exact d.profile_zero)

theorem radialHomeomorph_apply (x : E) :
    d.radialHomeomorph x=(d.profile ‖x‖/‖x‖)•x :=
  d.orderIso.radialHomeomorph_apply (by exact d.profile_zero) x

@[simp] theorem norm_radialHomeomorph (x : E) : ‖d.radialHomeomorph x‖=d.profile ‖x‖ :=
  d.orderIso.norm_radialHomeomorph (by exact d.profile_zero) x

theorem radialHomeomorph_eq_self {x : E} (hx : d.outer ≤ ‖x‖) : d.radialHomeomorph x=x :=
  d.orderIso.radialHomeomorph_eq_self (by exact d.profile_zero) (d.profile_of_outer_le hx)

theorem radialHomeomorph_eq_self_of_target_eq (he : d.target=d.inner) (x : E) :
    d.radialHomeomorph x=x := by
  have ha : d.a=1 := by rw [a,he,div_self d.inner_pos.ne']
  have hb : d.b=1 := by
    rw [b,he,div_self (show d.outer-d.inner≠0 by linarith [d.inner_lt_outer])]
  apply d.orderIso.radialHomeomorph_eq_self (by exact d.profile_zero)
  change d.profile ‖x‖=‖x‖
  simp [profile,ha,hb]

theorem radialHomeomorph_inner_ball_iff (x : E) :
    ‖d.radialHomeomorph x‖ ≤ d.target ↔ ‖x‖ ≤ d.inner := by
  rw [norm_radialHomeomorph,←d.profile_inner]
  exact d.profile_strictMono.le_iff_le

theorem radialHomeomorph_outer_ball_iff (x : E) :
    ‖d.radialHomeomorph x‖ ≤ d.outer ↔ ‖x‖ ≤ d.outer := by
  rw [norm_radialHomeomorph]
  have h : d.profile ‖x‖ ≤ d.profile d.outer ↔ ‖x‖ ≤ d.outer := d.profile_strictMono.le_iff_le
  simpa only [d.profile_of_outer_le (t:=d.outer) le_rfl] using h

theorem radialHomeomorph_lipschitz : LipschitzWith (2*d.upperNN+d.upperNN) (d.radialHomeomorph : E→E) := by
  have hc : ∀ t : ℝ,0 ≤ t → |d.profile t| ≤ (d.upperNN : ℝ)*t := by
    intro t ht
    have h := d.profile_lipschitz.dist_le_mul t 0
    simpa only [Real.dist_eq,d.profile_zero,sub_zero,abs_of_nonneg ht] using h
  have hf : (d.radialHomeomorph : E→E)=(fun x : E => (d.profile ‖x‖/‖x‖)•x) :=
    funext d.radialHomeomorph_apply
  rw [hf]
  exact TauCeti.lipschitzWith_ofReal_div_norm_smul (𝕜:=ℝ) (E:=E) d.profile_lipschitz.lipschitzOnWith hc

theorem radialHomeomorph_symm_lipschitz :
    LipschitzWith (2*d.inverseNN+d.inverseNN) (d.radialHomeomorph.symm : E→E) := by
  have he0 : d.orderIso.symm 0=0 := by
    rw [OrderIso.symm_apply_eq,orderIso_apply,profile_zero]
  have hc : ∀ t : ℝ,0 ≤ t → |d.orderIso.symm t| ≤ (d.inverseNN : ℝ)*t := by
    intro t ht
    have h := d.inverse_lipschitz.dist_le_mul t 0
    simpa only [Real.dist_eq,he0,sub_zero,abs_of_nonneg ht] using h
  have hf : (d.radialHomeomorph.symm : E→E)=(fun x : E => (d.orderIso.symm ‖x‖/‖x‖)•x) := by
    funext x
    change (d.orderIso.radialHomeomorph (by exact d.profile_zero)).symm x=_
    rw [OrderIso.radialHomeomorph_symm,OrderIso.radialHomeomorph_apply]
  rw [hf]
  exact TauCeti.lipschitzWith_ofReal_div_norm_smul (𝕜:=ℝ) (E:=E) d.inverse_lipschitz.lipschitzOnWith hc

/-- Actual bilateral metric bounds for the entire radial homeomorphism. -/
theorem radialHomeomorph_dist_bounds (x y : E) :
    dist (d.radialHomeomorph x) (d.radialHomeomorph y) ≤ ((2*d.upperNN+d.upperNN : ℝ≥0) : ℝ)*dist x y ∧
      dist x y ≤ ((2*d.inverseNN+d.inverseNN : ℝ≥0) : ℝ)*dist (d.radialHomeomorph x) (d.radialHomeomorph y) := by
  constructor
  · exact d.radialHomeomorph_lipschitz.dist_le_mul x y
  · simpa only [Homeomorph.symm_apply_apply] using
      d.radialHomeomorph_symm_lipschitz.dist_le_mul (d.radialHomeomorph x) (d.radialHomeomorph y)

end RicciVerification.Grushin.Wu.CollarSqueezeData
end
