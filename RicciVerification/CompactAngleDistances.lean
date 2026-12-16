module

public import RicciVerification.CompactFiberDistances

/-! Angle-sensitive refinement of `sphere_image_distance_le`. Reuses the
canonical Riemannian distance comparison and exact round-sphere distance
from TauCeti (Apache-2.0), retaining the actual angle instead of bounding
it by pi. -/
@[expose] public section
open Bundle TauCeti.Manifold InnerProductGeometry
open scoped ContDiff Manifold NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

theorem sphere_image_distance_le_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n+1)] (hn : n ≠ 0)
    {p m : ℕ} {S C : ℝ} (hS : 0 < S) (hC : 0 < C)
    (f : Metric.sphere (0 : E) 1 → Manifold p m)
    (hf : ContMDiff (𝓡 n) (model p m) 1 f)
    (hmetric : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      (riemannianMetric p m S hS).inner (f x)
        (mfderiv (𝓡 n) (model p m) f x v) (mfderiv (𝓡 n) (model p m) f x v) ≤ C ^ 2 * ‖v‖ ^ 2)
    (x y : Metric.sphere (0 : E) 1) :
    @dist (Manifold p m) (pathMetricSpace p m S hS).toDist (f x) (f y) ≤
      C * angle (x : E) (y : E) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  let Cnn : ℝ≥0 := ⟨C, hC.le⟩
  have hCn0 : Cnn ≠ 0 := by
    intro h
    have hc := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact hC.ne' hc
  have hnorm : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      ‖mfderiv (𝓡 n) (model p m) f x v‖ ≤ Cnn * ‖v‖ := by
    intro x v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [(riemannianMetric p m S hS).norm_sq, mul_pow]
    exact hmetric x v
  have hdist := TauCeti.Manifold.riemannianEDist_le_mul hf hCn0 hnorm x y
  rw [TauCeti.riemannianEDist_sphere hn] at hdist
  have hcast : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hcast, ← ENNReal.ofReal_mul hC.le] at hdist
  have he : @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist (f x) (f y) ≤
      ENNReal.ofReal (C * angle (x : E) (y : E)) := by
    rw [pathMetricSpace_edist_eq]
    exact hdist
  rw [@edist_dist (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (angle_nonneg _ _))).mp he

theorem angular_distance_le_angle {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (s : ℝ) (z : HopfSphere m) (x y : Cartesian.RoundSphere p) :
    @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
      (angularMap S s z x) (angularMap S s z y) ≤
      Real.sqrt S * angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) := by
  apply sphere_image_distance_le_angle hp (by linarith) (Real.sqrt_pos.mpr (by linarith))
    (angularMap S s z) ((angularMap_contMDiff S s z).of_le (by simp))
  intro x v
  rw [Real.sq_sqrt (by linarith : 0 ≤ S)]
  exact angularMap_metric_le hS s z x v

#print axioms sphere_image_distance_le_angle
#print axioms angular_distance_le_angle
end
end RicciVerification.Compact
