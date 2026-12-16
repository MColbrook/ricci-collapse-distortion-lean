module

public import RicciVerification.BlowdownTruncatedMetric
public import RicciVerification.BlowdownLimitTruncatedDistance

/-! Actual metric-ball confinement of curves in either genuine positive
truncation. The canonical path-length inequality controls every intermediate
point; exact intrinsic/ambient identities transfer that control to the full
metrics. There is no assumed first-exit or convergence conclusion. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem rescaledTruncated_curve_origin_lt {m : ℕ} {R δ T L : ℝ} (hR : 0<R) (hδ : 0<δ) :
    letI := truncatedRescaledBundle δ m hR
    ∀(γ : ℝ → TruncatedBase δ m) (a : TruncatedBase δ m),
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Reduced.Space m) 1 γ (Set.Icc (0 : ℝ) 1) → γ 0=a →
      Manifold.pathELength 𝓘(ℝ,Reduced.Space m) γ 0 1<ENNReal.ofReal L →
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 a.val<T →
      ∀t∈Set.Icc (0 : ℝ) 1,
        @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 (γ t).val<T+L := by
  letI := truncatedRescaledBundle δ m hR
  letI : MetricSpace (TruncatedBase δ m) := truncatedRescaledMetricSpace δ m hR
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedRescaledMetricSpace δ m hR).toPseudoMetricSpace
  letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedRescaledMetricSpace δ m hR).toPseudoEMetricSpace
  letI : Dist (TruncatedBase δ m) := (truncatedRescaledMetricSpace δ m hR).toDist
  letI : EDist (TruncatedBase δ m) := (truncatedRescaledMetricSpace δ m hR).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) :=
    truncatedRescaledMetricSpace_isRiemannian δ m hR
  intro γ a hγ hstart hlen h0 t ht
  have hball := TauCeti.Manifold.mem_ball_of_pathELength_lt hγ hstart hlen ht
  have hseg : @dist (TruncatedBase δ m) (truncatedRescaledMetricSpace δ m hR).toDist a (γ t)<L := by
    simpa only [Metric.mem_ball,dist_comm] using hball
  rw [truncatedRescaledMetricSpace_dist_eq hδ hR] at hseg
  have htri := @dist_triangle (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace
    0 a.val (γ t).val
  linarith only [hseg,htri,h0]

 theorem limitTruncated_curve_reference_lt {m : ℕ} {δ T L : ℝ} (hδ : 0<δ)
    (o : Cartesian.WarpedBase m) :
    letI := truncatedLimitBundle δ m hδ
    ∀(γ : ℝ → TruncatedBase δ m) (a : TruncatedBase δ m),
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Reduced.Space m) 1 γ (Set.Icc (0 : ℝ) 1) → γ 0=a →
      Manifold.pathELength 𝓘(ℝ,Reduced.Space m) γ 0 1<ENNReal.ofReal L →
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist o (truncatedToPositive hδ a)<T →
      ∀t∈Set.Icc (0 : ℝ) 1,
        @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist o
          (truncatedToPositive hδ (γ t))<T+L := by
  letI := truncatedLimitBundle δ m hδ
  letI : MetricSpace (TruncatedBase δ m) := truncatedLimitMetricSpace δ m hδ
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace
  letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoEMetricSpace
  letI : Dist (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toDist
  letI : EDist (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) :=
    truncatedLimitMetricSpace_isRiemannian δ m hδ
  intro γ a hγ hstart hlen h0 t ht
  have hball := TauCeti.Manifold.mem_ball_of_pathELength_lt hγ hstart hlen ht
  have hseg : @dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toDist a (γ t)<L := by
    simpa only [Metric.mem_ball,dist_comm] using hball
  rw [truncatedLimit_dist_eq hδ] at hseg
  have htri := @dist_triangle (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace
    o (truncatedToPositive hδ a) (truncatedToPositive hδ (γ t))
  linarith only [hseg,htri,h0]

#print axioms rescaledTruncated_curve_origin_lt
#print axioms limitTruncated_curve_reference_lt

end
end RicciVerification.Blowdown
