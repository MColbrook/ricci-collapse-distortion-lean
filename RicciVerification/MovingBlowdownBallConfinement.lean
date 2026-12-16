module

public import RicciVerification.MovingBlowdownNativeBounds
public import RicciVerification.SuppliedMetricLocalCoverage

/-! Genuine escaping-base ball confinement. Compact-ball first exit
controls every point of the actual moving path-metric ball, including
points not initially known to be in the coordinate region. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingMetricBall_eventually_flat_bound {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T : ℝ} (hT : 0<T) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q : Reduced.Space m,
      @dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist 0 q<T →
      @dist (Reduced.Space m) (flatMetricSpace m).toDist 0 q≤
        (11/10 : ℝ)*@dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist 0 q := by
  let C : ℝ≥0 := 11/10
  have hC : 1<(C : ℝ) := by norm_num [C]
  have hb := movingMetrics_eventually_factor_on_compact hr hrel hscale
    (flatMetricSpace_closedBall_isCompact m 0 (4*T)) hC
  filter_upwards [hb] with i hi hR q hq
  letI : MetricSpace (Reduced.Space m) := flatMetricSpace m
  letI : PseudoMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Reduced.Space m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (flatMetricSpace m).toPseudoEMetricSpace
  letI : UniformSpace (Reduced.Space m) := (flatMetricSpace m).toUniformSpace
  letI : Dist (Reduced.Space m) := (flatMetricSpace m).toDist
  letI : EDist (Reduced.Space m) := (flatMetricSpace m).toEDist
  have he (a b : Reduced.Space m) : MetricScaling.intrinsicEDist (flatRiemannianMetric m) a b=edist a b :=
    (flatMetricSpace_edist_eq m a b).symm
  have hc : IsCompact {z : Reduced.Space m | MetricScaling.intrinsicEDist (flatRiemannianMetric m) 0 z≤ENNReal.ofReal (4*T)} := by
    simp only [he]
    have hset : {z : Reduced.Space m | edist 0 z≤ENNReal.ofReal (4*T)}=
        Metric.closedEBall 0 (ENNReal.ofReal (4*T)) := by
      ext z
      exact Metric.mem_closedEBall'.symm
    rw [hset,Metric.closedEBall_ofReal (by positivity : 0≤4*T)]
    exact flatMetricSpace_closedBall_isCompact m 0 (4*T)
  have hlo (z : Reduced.Space m)
      (hz : MetricScaling.intrinsicEDist (flatRiemannianMetric m) 0 z<ENNReal.ofReal (4*T))
      (v : TangentSpace 𝓘(ℝ,Reduced.Space m) z) :
      (flatRiemannianMetric m).inner z v v≤(C : ℝ)^2*(movingMetric m (r i) (scale i) hR).inner z v v := by
    have hz' : dist (0 : Reduced.Space m) z<4*T := by
      rw [he,edist_dist] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<4*T)).mp hz
    exact (hi hR z (Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hz'.le)) v).2
  have hgap : (C : ℝ≥0∞)*ENNReal.ofReal T≤ENNReal.ofReal (4*T) := by
    rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    norm_num [C]
    linarith
  have hm (a b : Reduced.Space m) : MetricScaling.intrinsicEDist (movingMetric m (r i) (scale i) hR) a b=
      @edist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toEDist a b := rfl
  have htarget : MetricScaling.intrinsicEDist (movingMetric m (r i) (scale i) hR) 0 q<ENNReal.ofReal T := by
    rw [hm,@edist_dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hq
  have h := Geometry.suppliedMetric_edist_le_of_small_target (flatRiemannianMetric m)
    (movingMetric m (r i) (scale i) hR) (by norm_num [C]) hc hlo hgap htarget
  rw [he,hm] at h
  have hmfin : @edist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toEDist 0 q≠⊤ :=
    @edist_ne_top (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace 0 q
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hmfin) h
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,
    @edist_dist (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace,
    @edist_dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 q),
    ENNReal.toReal_ofReal (@dist_nonneg (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toPseudoMetricSpace 0 q)] at ht
  simpa only [C,NNReal.coe_div,NNReal.coe_ofNat] using ht

 theorem movingMetricBall_eventually_in_flatBall {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T : ℝ} (hT : 0<T) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q : Reduced.Space m,
      @dist (Reduced.Space m) (movingMetricSpace m (r i) (scale i) hR).toDist 0 q<T →
      @dist (Reduced.Space m) (flatMetricSpace m).toDist 0 q<2*T := by
  filter_upwards [movingMetricBall_eventually_flat_bound hr hrel hscale hT] with i hi hR q hq
  have hb := hi hR q hq
  nlinarith only [hb,hq,hT]

#print axioms movingMetricBall_eventually_flat_bound
#print axioms movingMetricBall_eventually_in_flatBall
end
end RicciVerification.Blowdown