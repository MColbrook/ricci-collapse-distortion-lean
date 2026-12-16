module

public import RicciVerification.CompactMeridianDistance
public import RicciVerification.CompactPoleDensity

/-! Genuine one-Lipschitz meridian projection for the compact Riemannian
path distance, and the resulting source lower diameter estimate. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 theorem approximateMeridian_lipschitz {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith 1 (@approximateMeridian p m S c) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Manifold p m) :=
    pathMetricSpace_isRiemannian p m S hS
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((approximateMeridian_contMDiff p m S hc0 hc1).of_le (by simp)) one_ne_zero
  intro q u
  simp only [NNReal.coe_one, one_mul]
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv (model p m) (approximateMeridian S c) q u‖ ≤ ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := approximateMeridian_differential_sq_le hS hc0 hc1 q u
  simpa only [Real.norm_eq_abs, sq_abs, (riemannianMetric p m S hS).norm_sq] using h

 def meridianProjection {p m : ℕ} (S : ℝ) (q : Manifold p m) : ℝ :=
  S * Real.arccos (height q)

/-- The nonsmooth pole-to-pole meridian coordinate is one-Lipschitz for
the actual compact Riemannian path metric. -/
theorem meridianProjection_lipschitz {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith 1 (@meridianProjection p m S) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  have hlim : Tendsto (fun c : ℝ =>
      dist (approximateMeridian S c x) (approximateMeridian S c y))
      (𝓝[<] (1 : ℝ)) (𝓝 (dist (meridianProjection S x) (meridianProjection S y))) := by
    have hx : Continuous (fun c : ℝ => approximateMeridian S c x) :=
      continuous_const.mul (Real.continuous_arccos.comp (continuous_id.mul continuous_const))
    have hy : Continuous (fun c : ℝ => approximateMeridian S c y) :=
      continuous_const.mul (Real.continuous_arccos.comp (continuous_id.mul continuous_const))
    convert! (hx.dist hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1 <;>
      simp only [approximateMeridian, meridianProjection, one_mul]
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with c hc1 hc0
  simpa only [NNReal.coe_one, one_mul] using
    (approximateMeridian_lipschitz hS hc0.le hc1).dist_le_mul x y

 def northPole {p m : ℕ} (z : HopfSphere m) : Manifold p m :=
  (latitudeSphere 1 (0, unitDirection p), z)

 def southPole {p m : ℕ} (z : HopfSphere m) : Manifold p m :=
  (latitudeSphere 1 (Real.pi, unitDirection p), z)

 theorem northPole_height {p m : ℕ} (z : HopfSphere m) : height (@northPole p m z) = 1 := by
  simp [height, northPole, latitudeSphere, latitudeMap, θ]

 theorem southPole_height {p m : ℕ} (z : HopfSphere m) : height (@southPole p m z) = -1 := by
  simp [height, southPole, latitudeSphere, latitudeMap, θ]

 theorem pole_distance_lower {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    Real.pi * S ≤ dist (@northPole p m z) (@southPole p m z) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  have h := (meridianProjection_lipschitz (p := p) (m := m) hS).dist_le_mul
    (northPole z) (southPole z)
  simpa only [NNReal.coe_one, one_mul, meridianProjection, northPole_height, southPole_height,
    Real.arccos_one, Real.arccos_neg_one, mul_zero, dist_zero_left,
    Real.norm_eq_abs, abs_mul, abs_of_pos hS, abs_of_pos Real.pi_pos, mul_comm] using h

 def unitHopf (m : ℕ) : HopfSphere m :=
  ⟨PiLp.single 2 (0 : Fin (m + 1)) (1 : ℂ), by
    simp only [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

 theorem diameter_lower {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    Real.pi * S ≤ Metric.diam (Set.univ : Set (Manifold p m)) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  have hbounded := (isCompact_univ : IsCompact (Set.univ : Set (Manifold p m))).isBounded
  exact (pole_distance_lower hS (unitHopf m)).trans
    (Metric.dist_le_diam_of_mem hbounded (Set.mem_univ _) (Set.mem_univ _))

#print axioms approximateMeridian_lipschitz
#print axioms meridianProjection_lipschitz
#print axioms pole_distance_lower
#print axioms diameter_lower

end
end RicciVerification.Compact