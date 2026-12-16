module

public import RicciVerification.BlowdownTruncatedComparison

/-! True rescaled distances bounded by limiting distances on fixed positive
coordinate boxes, without assuming the endpoints already lie in a bounded
rescaled ball. Actual limiting near-minimizers are independently confined. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 theorem truncated_rescaled_distance_eventually_le_on_box (m : ℕ) {δ B C : ℝ}
    (hδ : 0<δ) (hB : 0≤B) (hC : 1<C) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀a b : TruncatedBase δ m,
      ‖a.val‖≤B → ‖b.val‖≤B →
        @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a.val b.val≤
          C*@dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
            (truncatedToPositive hδ a) (truncatedToPositive hδ b) := by
  let K : ℝ := (2*(m : ℝ)+3)*B+2
  have hK : 0<K := by
    dsimp [K]
    positivity
  have hcomp := truncatedMetrics_eventually_factor_on_box (m := m)
    (B := limitBallBoxBound (3*K+1)) hδ hC
  filter_upwards [hcomp] with R hcomp hR a b ha hb
  have hcoords (q : TruncatedBase δ m) : Cartesian.warpedBaseToReduced (truncatedToPositive hδ q)=q.val :=
    congrFun (truncatedToPositive_comp hδ m) q
  have hrefa : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
      (limitReference m) (truncatedToPositive hδ a)<K := by
    have hbound := limitReference_distance_bound (B := B) (truncatedToPositive hδ a)
      (by rw [hcoords];exact ha)
    dsimp [K]
    linarith only [hbound]
  have hrefb : @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
      (limitReference m) (truncatedToPositive hδ b)<K := by
    have hbound := limitReference_distance_bound (B := B) (truncatedToPositive hδ b)
      (by rw [hcoords];exact hb)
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

#print axioms truncated_rescaled_distance_eventually_le_on_box
end
end RicciVerification.Blowdown
