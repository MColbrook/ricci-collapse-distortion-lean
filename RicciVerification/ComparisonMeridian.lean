module

public import RicciVerification.ComparisonDistance
public import RicciVerification.CompactMeridianIsometry

/-! Actual comparison meridian distances. Reuses the metric-independent
source coordinates and differentiations, and adapts the already checked
project meridian approximation argument with the actual comparison tensor.
The Hopf contribution is the nonnegative unit round energy. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

theorem pole_height_dual_tensor {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (v : Compact.Ambient p m)
    (hv : inner ℝ (q.1 : PoleAmbient p) v.1 = 0) :
    S^2*(v.1 0)^2 ≤ (1-((q.1 : PoleAmbient p) 0)^2)*tensor S (Compact.inclusion q) v v := by
  have h := Compact.pole_height_dual_tensor hS q (v.1,0) hv
  have hfirst : S^2*(v.1 0)^2 ≤ (1-((q.1 : PoleAmbient p) 0)^2)*
      ((S^2*D S (inclusion q))*inner ℝ v.1 v.1 + (S^4*K S (inclusion q))*(v.1 0*v.1 0)) := by
    simpa only [Compact.tensor_apply, Compact.η_apply, Prod.fst, Prod.snd,
      inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero] using h
  have hx : 0 ≤ 1-((q.1 : PoleAmbient p) 0)^2 := by
    nlinarith [Compact.pole_height_sq_add_tail_norm_sq q.1,
      sq_nonneg ‖Compact.poleTail p (q.1 : PoleAmbient p)‖]
  have he := mul_nonneg hx (real_inner_self_nonneg : 0 ≤ inner ℝ v.2 v.2)
  rw [tensor_apply]
  nlinarith only [hfirst,he]

theorem height_dual_metric {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    S^2*((mvfderiv (model p m) Compact.inclusion q u).1 0)^2 ≤
      (1-((q.1 : PoleAmbient p) 0)^2)*(riemannianMetric p m S hS).inner q u u := by
  rw [riemannianMetric_inner]
  apply pole_height_dual_tensor hS
  rw [Compact.inclusion_mvfderiv]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere q.1 u.1

 theorem approximateMeridian_differential_sq_le {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hc0 : 0 ≤ c) (hc1 : c < 1) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    (mvfderiv (model p m) (approximateMeridian S c) q u) ^ 2 ≤
      (riemannianMetric p m S hS).inner q u u := by
  let h : ℝ := height q
  let dh : ℝ := (mvfderiv (model p m) inclusion q u).1 0
  let g : ℝ := (riemannianMetric p m S hS).inner q u u
  have hmetric : 0 ≤ g := by
    by_cases hu : u = 0
    · simp [g, hu]
    · exact ((riemannianMetric p m S hS).pos q u hu).le
  have hb := abs_lt.mp (approxHeight_abs_lt_one hc0 hc1 q)
  have hden : 0 < 1 - (c * h) ^ 2 := by
    have hp : 0 < (1 - c * h) * (1 + c * h) :=
      mul_pos (by dsimp [h]; linarith [hb.2]) (by dsimp [h]; linarith [hb.1])
    nlinarith
  have hc : c ^ 2 ≤ 1 := by
    have hp : 0 ≤ (1 - c) * (1 + c) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbound : S ^ 2 * dh ^ 2 ≤ (1 - h ^ 2) * g := height_dual_metric hS q u
  have hscaled := mul_le_mul_of_nonneg_left hbound (sq_nonneg c)
  have hcoeff : c ^ 2 * (1 - h ^ 2) ≤ 1 - (c * h) ^ 2 := by nlinarith
  have hfull : S ^ 2 * c ^ 2 * dh ^ 2 ≤ (1 - (c * h) ^ 2) * g := by
    calc
      _ = c ^ 2 * (S ^ 2 * dh ^ 2) := by ring
      _ ≤ c ^ 2 * ((1 - h ^ 2) * g) := hscaled
      _ = (c ^ 2 * (1 - h ^ 2)) * g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hmetric
  rw [approximateMeridian_mvfderiv S hc0 hc1]
  change (S * (-(1 / Real.sqrt (1 - (c * h) ^ 2)) * c) * dh) ^ 2 ≤ g
  calc
    _ = (S ^ 2 * c ^ 2 * dh ^ 2) / Real.sqrt (1 - (c * h) ^ 2) ^ 2 := by ring
    _ = (S ^ 2 * c ^ 2 * dh ^ 2) / (1 - (c * h) ^ 2) := by
      rw [Real.sq_sqrt hden.le]
    _ ≤ g := (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hfull)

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


end
end RicciVerification.Comparison
