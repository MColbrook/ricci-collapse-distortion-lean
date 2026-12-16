module

public import RicciVerification.BlowdownRescaledMetric
public import RicciVerification.RadialMotion

/-! Uniform singular-region truncation errors for the actual rescaled
path metric. The radius clamp is the actual coordinate map, commutes
with positive rescaling and has cost at most delta at every nonnegative
radius, including the axis. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace RicciVerification.Blowdown
noncomputable section

 theorem rescaling_radialClamp {m : ℕ} {R : ℝ} (hR : 0<R) (δ : ℝ) (q : Reduced.Space m) :
    rescaling m R (radialClamp δ q)=radialClamp (R*δ) (rescaling m R q) := by
  apply Prod.ext
  · funext i
    change R*max δ |Reduced.radial q|=max (R*δ) |R*Reduced.radial q|
    rw [abs_mul,abs_of_pos hR,mul_max_of_nonneg _ _ hR.le]
  · rfl

 theorem rescaled_radialClamp_dist_le {m : ℕ} {R δ : ℝ} (hR : 0<R) (hδ : 0<δ)
    (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (radialClamp δ x) (radialClamp δ y)≤
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist x y := by
  simp only [rescaledMetricSpace_dist hR,rescaling_radialClamp hR]
  exact div_le_div_of_nonneg_right (radialClamp_dist_le (mul_pos hR hδ) _ _) hR.le

 theorem rescaled_radialClamp_moves_le {m : ℕ} {R δ : ℝ} (hR : 0<R) (hδ : 0<δ)
    (q : Reduced.Space m) (hq : 0≤Reduced.radial q) :
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist q (radialClamp δ q)≤δ := by
  rw [rescaledMetricSpace_dist hR,rescaling_radialClamp hR]
  apply (div_le_iff₀ hR).mpr
  have h := radialClamp_moves_le (mul_pos hR hδ) (rescaling m R q)
    (by rw [rescaling_radial];exact mul_nonneg hR.le hq)
  exact h.trans_eq (mul_comm R δ)

 theorem rescaled_radialClamp_pair_error {m : ℕ} {R δ : ℝ} (hR : 0<R) (hδ : 0<δ)
    (x y : Reduced.Space m) (hx : 0≤Reduced.radial x) (hy : 0≤Reduced.radial y) :
    |@dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (radialClamp δ x) (radialClamp δ y)-
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist x y|≤2*δ := by
  simp only [rescaledMetricSpace_dist hR,rescaling_radialClamp hR]
  rw [←sub_div,abs_div,abs_of_pos hR]
  apply (div_le_iff₀ hR).mpr
  have h := radialClamp_pair_error (mul_pos hR hδ) (rescaling m R x) (rescaling m R y)
    (by rw [rescaling_radial];exact mul_nonneg hR.le hx)
    (by rw [rescaling_radial];exact mul_nonneg hR.le hy)
  exact h.trans_eq (by ring)

 theorem radialClamp_radial_ge {m : ℕ} (δ : ℝ) (q : Reduced.Space m) :
    δ≤Reduced.radial (radialClamp δ q) := le_max_left _ _

 theorem rescaled_radialClamp_origin_dist_le {m : ℕ} {R δ : ℝ} (hR : 0<R) (hδ : 0<δ)
    (q : Reduced.Space m) (hq : 0≤Reduced.radial q) :
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 (radialClamp δ q)≤
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 q+δ := by
  have ht := @dist_triangle (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace
    0 q (radialClamp δ q)
  exact ht.trans (add_le_add le_rfl (rescaled_radialClamp_moves_le hR hδ q hq))

#print axioms rescaling_radialClamp
#print axioms rescaled_radialClamp_dist_le
#print axioms rescaled_radialClamp_moves_le
#print axioms rescaled_radialClamp_pair_error
#print axioms radialClamp_radial_ge
#print axioms rescaled_radialClamp_origin_dist_le

end
end RicciVerification.Blowdown
