module

public import RicciVerification.MovingBlowdownLocalDistance
public import RicciVerification.MovingBlowdownBallConfinement
public import RicciVerification.PointedMetricApproximation

/-! Genuine escaping moving-base limit to literal standard R^(2m+2).
The maps are the actual proved linear coordinate equivalences. Distortion
is uniform on full moving path-metric balls; exact inverse coordinates
supply the radius-loss ball coverage. Both uses of near-minimizing paths
have already been justified by compact-ball first exit. This is the base
factor, not yet the full source manifold or spherical-factor classification. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingBase_eventually_pointed_approximation {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      Geometry.IsPointedMetricApproximation (movingMetricSpace m (r i) (scale i) hR)
        (inferInstance : MetricSpace (FlatSpace m)) 0 0 (flatCoordinates m) T ε := by
  letI : MetricSpace (Reduced.Space m) := flatMetricSpace m
  letI : PseudoMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoMetricSpace
  letI : Dist (Reduced.Space m) := (flatMetricSpace m).toDist
  have he := movingDistance_eventually_error_on_flatBall (m := m) hr hrel hscale
    (show 0<2*T by positivity) (show 0<ε/2 by positivity)
  have hc := movingMetricBall_eventually_in_flatBall (m := m) hr hrel hscale hT
  filter_upwards [he,hc] with i hi hconf hR
  refine ⟨map_zero _,?_,?_⟩
  · intro x y hx hy
    have hx' : x∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 (2*T) := by
      apply Metric.mem_closedBall.mpr
      rw [@dist_comm (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x 0]
      exact (hconf hR x hx).le
    have hy' : y∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 (2*T) := by
      apply Metric.mem_closedBall.mpr
      rw [@dist_comm (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace y 0]
      exact (hconf hR y hy).le
    have hh := hi hR x hx' y hy'
    rw [flatMetricSpace_dist] at hh
    apply lt_trans ?_ (show ε/2<ε by linarith)
    simpa only [abs_sub_comm] using hh
  · intro y hy
    let x : Reduced.Space m := (flatCoordinates m).symm y
    have hximage : flatCoordinates m x=y := (flatCoordinates m).apply_symm_apply y
    have hzero : (0 : Reduced.Space m)∈
        @Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 (2*T) := by
      apply Metric.mem_closedBall.mpr
      rw [@dist_self (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace]
      positivity
    have hxflat : @dist (Reduced.Space m) (flatMetricSpace m).toDist 0 x=dist (0 : FlatSpace m) y := by
      rw [flatMetricSpace_dist,map_zero,hximage]
    have hxball : x∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 (2*T) := by
      apply Metric.mem_closedBall.mpr
      rw [@dist_comm (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x 0,hxflat]
      linarith
    have hh := hi hR 0 hzero x hxball
    have hupper := (abs_lt.mp hh).2
    rw [hxflat] at hupper
    refine ⟨x,by linarith,?_⟩
    rw [hximage,dist_self]
    exact hε

 theorem escaping_movingBase_flat_approximations {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      Geometry.IsPointedMetricApproximation (movingMetricSpace m (r i) (scale i) hR)
        (inferInstance : MetricSpace (FlatSpace m)) 0 0 (flatCoordinates m) T ε := by
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  exact movingBase_eventually_pointed_approximation hr hrel
    ((hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h => h.ne') hT hε

#print axioms movingBase_eventually_pointed_approximation
#print axioms escaping_movingBase_flat_approximations
end
end RicciVerification.Blowdown