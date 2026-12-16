module

public import RicciVerification.MovingBlowdownFibreCollapse
public import RicciVerification.MovingBlowdownLocalDistance

/-! True uniform full-manifold distance distortion in the escaping
sphere-collapse regime f(r_i)/R_i -> 0. Both the actual moving base
comparison and the genuine spherical-fibre errors are used. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingFullToFlat_eventually_distance_error {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} (hp : p≠0)
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 0))
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀x y : Cartesian.Space p m,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingFullBasepoint p m (r i)) x<T →
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingFullBasepoint p m (r i)) y<T →
      |dist (movingFullToFlat (r i) (scale i) x) (movingFullToFlat (r i) (scale i) y)-
        @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y|<ε := by
  letI : MetricSpace (Reduced.Space m) := flatMetricSpace m
  letI : PseudoMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoMetricSpace
  letI : Dist (Reduced.Space m) := (flatMetricSpace m).toDist
  have hb := movingDistance_eventually_error_on_flatBall (m := m) hr hrel hscale
    (show 0<2*T by positivity) (show 0<ε/2 by positivity)
  have hbox := movingFullCoordinates_eventually_flat_bound (p := p) (m := m) hr hrel hscale hT
  have hrad := movingFullRadius_eventually_le (p := p) (m := m) hr hrel hscale hT
  have herr := (movingSphericalError_tendsto_zero hr hrel hf (2*T)).eventually
    (gt_mem_nhds (show 0<ε/8 by positivity))
  filter_upwards [hb,hbox,hrad,herr] with i hi hbi hri hei hR x y hx hy
  have hxf : movingFullCoordinates (r i) (scale i) x∈Metric.closedBall 0 (2*T) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    exact (hbi hR x hx).le
  have hyf : movingFullCoordinates (r i) (scale i) y∈Metric.closedBall 0 (2*T) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    exact (hbi hR y hy).le
  have hbase := hi hR _ hxf _ hyf
  have hbase' : |dist (movingFullToFlat (r i) (scale i) x) (movingFullToFlat (r i) (scale i) y)-
      @dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist
        (movingFullCoordinates (r i) (scale i) x) (movingFullCoordinates (r i) (scale i) y)|<ε/2 := by
    simpa only [flatMetricSpace_dist,movingFullToFlat,abs_sub_comm] using hbase
  have hpair := movingFullCoordinates_pair_error hp hR x y (hri hR x hx) (hri hR y hy)
  have ht := abs_sub_le
    (dist (movingFullToFlat (r i) (scale i) x) (movingFullToFlat (r i) (scale i) y))
    (@dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist
      (movingFullCoordinates (r i) (scale i) x) (movingFullCoordinates (r i) (scale i) y))
    (@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y)
  linarith only [ht,hbase',hpair,hei,hε]

#print axioms movingFullToFlat_eventually_distance_error
end
end RicciVerification.Blowdown