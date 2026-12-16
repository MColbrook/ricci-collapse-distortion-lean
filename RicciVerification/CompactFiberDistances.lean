module

public import RicciVerification.CompactFiberGeometry
public import RicciVerification.CompactFibreWeights
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance

/-! Actual ambient distances along the compact latitude/Hopf fibres.
The comparison uses genuine Riemannian extended distances and the exact
round-sphere angle formula, not the sphere's ambient chord metric.
TauCeti distance/round-sphere results are reused under Apache-2.0. -/
@[expose] public section
open Bundle TauCeti.Manifold InnerProductGeometry
open scoped BigOperators Bundle ContDiff Manifold Topology NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 theorem roundBilinearForm_diagonal {p : ℕ} (x : Cartesian.RoundSphere p)
    (v : TangentSpace (𝓡 p) x) : Cartesian.roundBilinearForm x v v = ‖v‖ ^ 2 := by
  have h := (TauCeti.inner_tangentSpace_sphere x v v).symm
  exact h.trans (real_inner_self_eq_norm_sq v)

 theorem hopfHorizontalForm_nonneg {m : ℕ} (z : HopfSphere m)
    (v : TangentSpace (𝓡 (2 * m + 1)) z) : 0 ≤ hopfHorizontalForm z v v := by
  have h := real_inner_mul_inner_self_le (Complex.I • (z : HopfAmbient m))
    (hopfInclusionTangent z v)
  rw [hopfCircle_inner_self, one_mul] at h
  exact sub_nonneg.mpr h

 theorem hopf_round_diagonal {m : ℕ} (z : HopfSphere m)
    (v : TangentSpace (𝓡 (2 * m + 1)) z) :
    hopfHorizontalForm z v v + (hopfOneForm z v * hopfOneForm z v) = ‖v‖ ^ 2 := by
  change (inner ℝ (hopfInclusionTangent z v) (hopfInclusionTangent z v) -
    hopfOneForm z v * hopfOneForm z v) + (hopfOneForm z v * hopfOneForm z v) = _
  rw [sub_add_cancel]
  exact (TauCeti.inner_tangentSpace_sphere z v v).symm.trans (real_inner_self_eq_norm_sq v)

 theorem meridianRadius_abs_le {S : ℝ} (hS : 0 ≤ S) (s : ℝ) :
    |meridianRadius S s| ≤ S := by
  rw [meridianRadius, abs_mul, abs_of_nonneg hS]
  exact mul_le_of_le_one_right hS (Real.abs_sin_le_one _)

 theorem angularMap_metric_le {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (s : ℝ)
    (z : HopfSphere m) (x : Cartesian.RoundSphere p) (v : TangentSpace (𝓡 p) x) :
    (riemannianMetric p m S (by linarith)).inner (angularMap S s z x)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x v)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x v) ≤ S * ‖v‖ ^ 2 := by
  rw [angularMap_metric, roundBilinearForm_diagonal]
  exact mul_le_mul_of_nonneg_right
    (paperF_square_le_radius (meridianRadius_abs_le (by linarith) s)) (sq_nonneg ‖v‖)

 theorem hopfMap_metric_le {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (s : ℝ)
    (x : Cartesian.RoundSphere p) (z : HopfSphere m) (v : TangentSpace (𝓡 (2 * m + 1)) z) :
    (riemannianMetric p m S (by linarith)).inner (hopfMap S s x z)
      (mfderiv (𝓡 (2 * m + 1)) (model p m) (hopfMap S s x) z v)
      (mfderiv (𝓡 (2 * m + 1)) (model p m) (hopfMap S s x) z v) ≤ S * ‖v‖ ^ 2 := by
  rw [hopfMap_metric]
  have hH := mul_le_mul_of_nonneg_right (horizontalWeight_le_radius hS (meridianRadius S s))
    (hopfHorizontalForm_nonneg z v)
  have hZ := mul_le_mul_of_nonneg_right (verticalWeight_le_radius hS (meridianRadius S s))
    (mul_self_nonneg (hopfOneForm z v))
  have hsum := add_le_add hH hZ
  calc
    _ ≤ S * hopfHorizontalForm z v v + S * (hopfOneForm z v * hopfOneForm z v) := hsum
    _ = S * ‖v‖ ^ 2 := by rw [← mul_add, hopf_round_diagonal]

 theorem sphere_image_distance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : n ≠ 0)
    {p m : ℕ} {S C : ℝ} (hS : 0 < S) (hC : 0 < C)
    (f : Metric.sphere (0 : E) 1 → Manifold p m)
    (hf : ContMDiff (𝓡 n) (model p m) 1 f)
    (hmetric : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      (riemannianMetric p m S hS).inner (f x)
        (mfderiv (𝓡 n) (model p m) f x v) (mfderiv (𝓡 n) (model p m) f x v) ≤ C ^ 2 * ‖v‖ ^ 2)
    (x y : Metric.sphere (0 : E) 1) :
    @dist (Manifold p m) (pathMetricSpace p m S hS).toDist (f x) (f y) ≤ Real.pi * C := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  let Cnn : ℝ≥0 := ⟨C, hC.le⟩
  have hCn0 : Cnn ≠ 0 := by intro h; have hc := congrArg (fun r : ℝ≥0 => (r : ℝ)) h; exact hC.ne' hc
  have hnorm : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      ‖mfderiv (𝓡 n) (model p m) f x v‖ ≤ Cnn * ‖v‖ := by
    intro x v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [(riemannianMetric p m S hS).norm_sq, mul_pow]
    exact hmetric x v
  have hdist := TauCeti.Manifold.riemannianEDist_le_mul hf hCn0 hnorm x y
  have hround : _root_.Manifold.riemannianEDist (𝓡 n) x y ≤ ENNReal.ofReal Real.pi := by
    rw [TauCeti.riemannianEDist_sphere hn]
    exact ENNReal.ofReal_le_ofReal (angle_le_pi _ _)
  have he : @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist (f x) (f y) ≤
      ENNReal.ofReal (Real.pi * C) := by
    rw [pathMetricSpace_edist_eq]
    refine hdist.trans ((mul_le_mul_of_nonneg_left hround (show (0 : ℝ≥0∞) ≤ (Cnn : ℝ≥0∞) from bot_le)).trans_eq ?_)
    have hcast : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [hcast, ← ENNReal.ofReal_mul hC.le, mul_comm]
  rw [@edist_dist (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le hC.le)).mp he

 theorem angular_distance_le {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (s : ℝ) (z : HopfSphere m) (x y : Cartesian.RoundSphere p) :
    @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
      (angularMap S s z x) (angularMap S s z y) ≤ Real.pi * Real.sqrt S := by
  apply sphere_image_distance_le hp (by linarith) (Real.sqrt_pos.mpr (by linarith))
    (angularMap S s z) ((angularMap_contMDiff S s z).of_le (by simp))
  intro x v
  rw [Real.sq_sqrt (by linarith : 0 ≤ S)]
  exact angularMap_metric_le hS s z x v

 theorem hopf_distance_le {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (s : ℝ) (x : Cartesian.RoundSphere p) (z w : HopfSphere m) :
    @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
      (hopfMap S s x z) (hopfMap S s x w) ≤ Real.pi * Real.sqrt S := by
  apply sphere_image_distance_le (show 2 * m + 1 ≠ 0 by omega)
    (by linarith) (Real.sqrt_pos.mpr (by linarith))
    (hopfMap S s x) ((hopfMap_contMDiff S s x).of_le (by simp))
  intro z v
  rw [Real.sq_sqrt (by linarith : 0 ≤ S)]
  exact hopfMap_metric_le hS s x z v

#print axioms angularMap_metric_le
#print axioms hopfMap_metric_le
#print axioms sphere_image_distance_le
#print axioms angular_distance_le
#print axioms hopf_distance_le

end
end RicciVerification.Compact