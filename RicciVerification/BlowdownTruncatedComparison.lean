module

public import RicciVerification.SuppliedMetricDistance
public import RicciVerification.BlowdownCompactRegions
public import RicciVerification.BlowdownCurveConfinement
public import RicciVerification.BlowdownLimitReferenceBound

/-! Ambient distance comparison on actual rescaled balls away from the
axis. Both directions use true near-minimizing paths and independently
proved coordinate confinement; the tensor limit is never used as a
substitute for an ambient distance argument. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

namespace RicciVerification.Blowdown
noncomputable section

local instance (δ : ℝ) (m : ℕ) : ConnectedSpace (TruncatedBase δ m) := truncatedRegion_connected δ m

 theorem truncatedRescaled_intrinsicEDist_eq {δ R : ℝ} {m : ℕ} (hδ : 0<δ) (hR : 0<R)
    (a b : TruncatedBase δ m) :
    MetricScaling.intrinsicEDist (truncatedRescaledMetric δ m hR) a b=
      ENNReal.ofReal (@dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a.val b.val) := by
  change @edist (TruncatedBase δ m) (truncatedRescaledMetricSpace δ m hR).toEDist a b=_
  rw [@edist_dist (TruncatedBase δ m) (truncatedRescaledMetricSpace δ m hR).toPseudoMetricSpace,
    truncatedRescaledMetricSpace_dist_eq hδ hR]

 theorem truncatedLimit_intrinsicEDist_eq {δ : ℝ} {m : ℕ} (hδ : 0<δ)
    (a b : TruncatedBase δ m) :
    MetricScaling.intrinsicEDist (truncatedLimitMetric δ m hδ) a b=
      ENNReal.ofReal (@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
        (truncatedToPositive hδ a) (truncatedToPositive hδ b)) := by
  change @edist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toEDist a b=_
  rw [@edist_dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace,
    truncatedLimit_dist_eq hδ]

 /-- Near-minimizers for the rescaled metric stay in its actual origin
 ball, hence in one fixed compact coordinate box. -/
 theorem truncated_limit_distance_eventually_le (m : ℕ) {δ T C : ℝ}
    (hδ : 0<δ) (hT : 0<T) (hC : 1<C) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀a b : TruncatedBase δ m,
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 a.val<T →
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 b.val<T →
        @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
          (truncatedToPositive hδ a) (truncatedToPositive hδ b)≤
            C*@dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a.val b.val := by
  have hbox := rescaled_ball_eventually_norm_le m (by linarith : 0<3*T+1)
  have hcomp := truncatedMetrics_eventually_factor_on_box (m := m)
    (B := ballBoxBound (3*T+1)) hδ hC
  filter_upwards [hbox,hcomp] with R hbox hcomp hR a b ha hb
  have hpair : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a.val b.val<2*T+1 := by
    have ht := @dist_triangle (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace a.val 0 b.val
    rw [@dist_comm (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace a.val 0] at ht
    linarith only [ht,ha,hb]
  have hnear : MetricScaling.intrinsicEDist (truncatedRescaledMetric δ m hR) a b<
      ENNReal.ofReal (2*T+1) := by
    rw [truncatedRescaled_intrinsicEDist_eq hδ hR]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<2*T+1)).mpr hpair
  have hd := Geometry.intrinsicEDist_le_mul_of_compare_on_short_paths
    (truncatedRescaledMetric δ m hR) (truncatedLimitMetric δ m hδ)
    (by linarith : 0<C) a b hnear (by
      intro γ hγ h0 h1 hlen t ht v
      letI := truncatedRescaledBundle δ m hR
      have hlen' : Manifold.pathELength 𝓘(ℝ,Reduced.Space m) γ 0 1<ENNReal.ofReal (2*T+1) := hlen
      have hcurve := rescaledTruncated_curve_origin_lt hR hδ γ a hγ h0 hlen' ha t ht
      have hnorm : ‖(γ t).val‖≤ballBoxBound (3*T+1) :=
        hbox hR (γ t).val (by linarith only [hcurve])
      exact (hcomp hR (γ t) hnorm v).2)
  rw [truncatedLimit_intrinsicEDist_eq hδ,truncatedRescaled_intrinsicEDist_eq hδ hR,
    ←ENNReal.ofReal_mul (by linarith : 0≤C)] at hd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith)
    (@dist_nonneg (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace _ _))).mp hd

 /-- Near-minimizers for the limiting metric are confined using the actual
 Euclidean/Grushin product distance, uniformly over rescaled-ball endpoints. -/
 theorem truncated_rescaled_distance_eventually_le (m : ℕ) {δ T C : ℝ}
    (hδ : 0<δ) (hT : 0<T) (hC : 1<C) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀a b : TruncatedBase δ m,
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 a.val<T →
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 b.val<T →
        @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a.val b.val≤
          C*@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
            (truncatedToPositive hδ a) (truncatedToPositive hδ b) := by
  let K : ℝ := (2*(m : ℝ)+3)*ballBoxBound T+2
  have hK : 0<K := by
    have hB : 0<ballBoxBound T := hT.trans_le (le_max_left _ _)
    dsimp [K]
    positivity
  have hbox := rescaled_ball_eventually_norm_le m hT
  have hcomp := truncatedMetrics_eventually_factor_on_box (m := m)
    (B := limitBallBoxBound (3*K+1)) hδ hC
  filter_upwards [hbox,hcomp] with R hbox hcomp hR a b ha hb
  have hcoords (q : TruncatedBase δ m) : Cartesian.warpedBaseToReduced (truncatedToPositive hδ q)=q.val :=
    congrFun (truncatedToPositive_comp hδ m) q
  have hrefa : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
      (limitReference m) (truncatedToPositive hδ a)<K := by
    have hbound := limitReference_distance_bound (B := ballBoxBound T) (truncatedToPositive hδ a)
      (by rw [hcoords];exact hbox hR a.val ha)
    dsimp [K]
    linarith only [hbound]
  have hrefb : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
      (limitReference m) (truncatedToPositive hδ b)<K := by
    have hbound := limitReference_distance_bound (B := ballBoxBound T) (truncatedToPositive hδ b)
      (by rw [hcoords];exact hbox hR b.val hb)
    dsimp [K]
    linarith only [hbound]
  have hpair : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
      (truncatedToPositive hδ a) (truncatedToPositive hδ b)<2*K+1 := by
    have ht := @dist_triangle (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace
      (truncatedToPositive hδ a) (limitReference m) (truncatedToPositive hδ b)
    rw [@dist_comm (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace
      (truncatedToPositive hδ a) (limitReference m)] at ht
    linarith only [ht,hrefa,hrefb]
  have hnear : MetricScaling.intrinsicEDist (truncatedLimitMetric δ m hδ) a b<
      ENNReal.ofReal (2*K+1) := by
    rw [truncatedLimit_intrinsicEDist_eq hδ]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<2*K+1)).mpr hpair
  have hd := Geometry.intrinsicEDist_le_mul_of_compare_on_short_paths
    (truncatedLimitMetric δ m hδ) (truncatedRescaledMetric δ m hR)
    (by linarith : 0<C) a b hnear (by
      intro γ hγ h0 h1 hlen t ht v
      letI := truncatedLimitBundle δ m hδ
      have hlen' : Manifold.pathELength 𝓘(ℝ,Reduced.Space m) γ 0 1<ENNReal.ofReal (2*K+1) := hlen
      have hcurve := limitTruncated_curve_reference_lt hδ (limitReference m) γ a hγ h0 hlen' hrefa t ht
      have hnorm : ‖(γ t).val‖≤limitBallBoxBound (3*K+1) := by
        rw [←hcoords]
        exact limit_ball_norm_bound (by linarith only [hcurve])
      exact (hcomp hR (γ t) hnorm v).1)
  rw [truncatedRescaled_intrinsicEDist_eq hδ hR,truncatedLimit_intrinsicEDist_eq hδ,
    ←ENNReal.ofReal_mul (by linarith : 0≤C)] at hd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith)
    (@dist_nonneg (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace _ _))).mp hd

#print axioms truncatedRescaled_intrinsicEDist_eq
#print axioms truncatedLimit_intrinsicEDist_eq
#print axioms truncated_limit_distance_eventually_le
#print axioms truncated_rescaled_distance_eventually_le
end
end RicciVerification.Blowdown
