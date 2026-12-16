module

public import RicciVerification.MovingBlowdownNativeBounds
public import RicciVerification.FlatMetricLocalDistance
public import RicciVerification.BlowdownDistanceError

/-! Actual two-sided moving/Euclidean ambient distance bounds on fixed
Euclidean balls. The uniform compact tensor limit supplies the native
bounds, and compact-ball first exit proves the ambient lower estimate.
Every threshold is chosen before all endpoints in the ball. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingDistance_eventually_factor_on_flatBall {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T : ℝ} (hT : 0<T)
    {C : ℝ≥0} (hC : 1<(C : ℝ)) (hCu : (C : ℝ)≤11/10) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∀x∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 T,
      ∀y∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 T,
      @dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist x y≤
        (C : ℝ)*@dist (Reduced.Space m) (flatMetricSpace m).toDist x y ∧
      @dist (Reduced.Space m) (flatMetricSpace m).toDist x y≤
        (C : ℝ)*@dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist x y := by
  have hb := movingMetrics_eventually_factor_on_compact hr hrel hscale
    (flatMetricSpace_closedBall_isCompact m 0 (4*T)) hC
  filter_upwards [hb] with i hi hR x hx y hy
  have h := flatMetric_ambient_edist_bounds_on_ball (movingMetric m (r i) (scale i) hR)
    hT (by exact_mod_cast (ne_of_gt (show (0 : ℝ)<C by linarith))) hCu (hi hR) hx hy
  have hm (a b : Reduced.Space m) :
      MetricScaling.intrinsicEDist (movingMetric m (r i) (scale i) hR) a b=
        @edist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toEDist a b := rfl
  simp_rw [hm,←flatMetricSpace_edist_eq] at h
  have hf : @edist (Reduced.Space m) (flatMetricSpace m).toEDist x y≠⊤ :=
    @edist_ne_top (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x y
  have hmfin : @edist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toEDist x y≠⊤ :=
    @edist_ne_top (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace x y
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) h.1
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hmfin) h.2
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hu hl
  rw [@edist_dist (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace,
    @edist_dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x y),
    ENNReal.toReal_ofReal (@dist_nonneg (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace x y)] at hu hl
  exact ⟨hu,hl⟩

 theorem movingDistance_eventually_error_on_flatBall {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∀x∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 T,
      ∀y∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 T,
      |@dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist x y-
        @dist (Reduced.Space m) (flatMetricSpace m).toDist x y|<ε := by
  let δ : ℝ := min (1/20) (ε/(8*(T+1)))
  have hden : 0<8*(T+1) := by positivity
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hε hden)
  have hδu : δ≤1/20 := min_le_left _ _
  have hδe : δ≤ε/(8*(T+1)) := min_le_right _ _
  let C : ℝ≥0 := ⟨1+δ,by positivity⟩
  have hC : 1<(C : ℝ) := by change 1<1+δ;linarith
  have hCu : (C : ℝ)≤11/10 := by change 1+δ≤11/10;linarith
  filter_upwards [movingDistance_eventually_factor_on_flatBall hr hrel hscale hT hC hCu] with i hi hR x hx y hy
  have hb := hi hR x hx y hy
  have hxy : @dist (Reduced.Space m) (flatMetricSpace m).toDist x y≤2*T := by
    have hx0 : @dist (Reduced.Space m) (flatMetricSpace m).toDist x 0≤T := hx
    have hy0 : @dist (Reduced.Space m) (flatMetricSpace m).toDist y 0≤T := hy
    have ht := @dist_triangle (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x 0 y
    rw [@dist_comm (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 y] at ht
    linarith
  have he := clamp_factor_error (D' := @dist (Reduced.Space m) (flatMetricSpace m).toDist x y)
    (D := @dist (Reduced.Space m) (flatMetricSpace m).toDist x y)
    (E' := @dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist x y)
    (E := @dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist x y)
    (C := (C : ℝ)) (δ := 0) hC.le hxy (by simp) (by simp) hb.1 hb.2
  have hmul : δ*(8*(T+1))≤ε := (le_div_iff₀ hden).mp hδe
  have hsmall : (C-1 : ℝ)*(2*T)<ε := by
    change (1+δ-1)*(2*T)<ε
    nlinarith only [hmul,hδ,hε]
  exact he.trans_lt (by simpa only [mul_zero,zero_add] using hsmall)

#print axioms movingDistance_eventually_factor_on_flatBall
#print axioms movingDistance_eventually_error_on_flatBall
end
end RicciVerification.Blowdown