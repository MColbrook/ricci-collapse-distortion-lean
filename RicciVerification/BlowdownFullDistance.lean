module

public import RicciVerification.BlowdownFullMaps
public import RicciVerification.BlowdownUniformDistance

/-! True uniform metric distortion of the fixed-pole blowdown maps on
all full-manifold rescaled balls. The spherical fibres are removed using
the actual quotient/section error, including the axis. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem fullToLimit_eventually_distance_error {p m : ℕ} (hp : p≠0) {T ε : ℝ}
    (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀x y : Cartesian.Space p m,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 x<T →
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 y<T →
        |dist (fullToLimit R x) (fullToLimit R y)-
          @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y|<ε := by
  have hbase := baseToLimit_eventually_distance_error m hT (by linarith : 0<ε/2)
  have hfibre := (sphericalError_tendsto_zero hT.le).eventually
    (gt_mem_nhds (by linarith : 0<ε/4))
  filter_upwards [hbase,hfibre] with R hbase hfibre hR x y hx hy
  have hxbase : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 (fullCoordinates R x)<T := by
    have h := fullCoordinates_dist_le hR (0 : Cartesian.Space p m) x
    rw [fullCoordinates_zero] at h
    exact h.trans_lt hx
  have hybase : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 (fullCoordinates R y)<T := by
    have h := fullCoordinates_dist_le hR (0 : Cartesian.Space p m) y
    rw [fullCoordinates_zero] at h
    exact h.trans_lt hy
  have hb := hbase hR (fullCoordinates R x) (fullCoordinates R y)
    (fullCoordinates_radial_nonneg hR x) (fullCoordinates_radial_nonneg hR y) hxbase hybase
  have hf := fullCoordinates_pair_error hp hR x y hx hy
  have ht := abs_sub_le (dist (fullToLimit R x) (fullToLimit R y))
    (@dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (fullCoordinates R x) (fullCoordinates R y))
    (@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y)
  change |dist (fullToLimit R x) (fullToLimit R y)-
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (fullCoordinates R x) (fullCoordinates R y)|<ε/2 at hb
  linarith only [ht,hb,hf,hfibre]

#print axioms fullToLimit_eventually_distance_error
end
end RicciVerification.Blowdown
