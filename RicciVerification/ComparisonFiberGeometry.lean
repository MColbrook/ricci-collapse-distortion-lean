module

public import RicciVerification.ComparisonMeridian
public import RicciVerification.CompactFiberGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine comparison meridian/fibre metrics and ambient path-distance
bounds. Only metric-independent sphere maps are reused from the source
construction; every target distance installs the comparison metric. -/
@[expose] public section
open Bundle TauCeti.Manifold InnerProductGeometry
open scoped BigOperators Bundle ContDiff Manifold Topology NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

private theorem angularRound_diagonal {p : ℕ} (x : Cartesian.RoundSphere p)
    (v : TangentSpace (𝓡 p) x) : Cartesian.roundBilinearForm x v v = ‖v‖^2 :=
  (TauCeti.inner_tangentSpace_sphere x v v).symm.trans (real_inner_self_eq_norm_sq v)

private theorem comparisonRadius_abs_le {S : ℝ} (hS : 0 ≤ S) (s : ℝ) :
    |Compact.meridianRadius S s| ≤ S := by
  rw [Compact.meridianRadius,abs_mul,abs_of_nonneg hS]
  exact mul_le_of_le_one_right hS (Real.abs_sin_le_one _)

/-- Adapted from the project's checked Compact.paperF_square_le_abs
in CompactFibreWeights.lean; the argument uses only the exact original f. -/
private theorem comparisonF_square_le_abs (r : ℝ) : (paperF r)^2 ≤ |r| := by
  have hU := paperU_pos r
  have hroot := Real.sq_sqrt hU.le
  have hroot0 := Real.sqrt_nonneg (paperU r)
  have har := abs_nonneg r
  have hs : |r| ≤ Real.sqrt (paperU r) := by
    have hsq := sq_abs r
    have hUr : r^2 ≤ paperU r := by dsimp [paperU]; linarith
    nlinarith
  rw [Cartesian.paperF_square,
    show (-(1 : ℝ)/2) = -((1 : ℝ)/2) by ring,
    Real.rpow_neg hU.le, ← Real.sqrt_eq_rpow]
  apply (mul_inv_le_iff₀ (Real.sqrt_pos.mpr hU)).mpr
  have hb := mul_le_mul_of_nonneg_left hs har
  simpa only [← pow_two,sq_abs] using hb

theorem meridianAmbientMap_tensor_pairing {p m : ℕ} {S : ℝ} (hS : S ≠ 0)
    (a : Compact.MeridianDomain p m) (v w : TangentSpace (Compact.meridianModel p m) a) :
    tensor S (Compact.meridianAmbientMap S a)
      (mvfderiv (Compact.meridianModel p m) (Compact.meridianAmbientMap S) a v)
      (mvfderiv (Compact.meridianModel p m) (Compact.meridianAmbientMap S) a w) =
      v.1.1*w.1.1 + paperF (Compact.meridianRadius S a.1.1)^2 *
        Cartesian.roundBilinearForm a.2 v.2 w.2 +
      inner ℝ (Compact.hopfInclusionTangent a.1.2 v.1.2)
        (Compact.hopfInclusionTangent a.1.2 w.1.2) := by
  rw [tensor_apply, Compact.meridianAmbientMap_mvfderiv, Compact.meridianAmbientMap_mvfderiv]
  have h := Compact.latitudeDerivative_pole_pairing hS a.1.1 v.1.1 w.1.1 a.2
    (a.1.2 : Compact.HopfAmbient m) (Cartesian.sphereInclusionTangent a.2 v.2)
    (Cartesian.sphereInclusionTangent a.2 w.2)
    (Compact.angularTangent_inner_radial a.2 v.2) (Compact.angularTangent_inner_radial a.2 w.2)
  dsimp only [Compact.meridianAmbientMap, Compact.meridianCoordinates]
  rw [h]
  rfl

theorem riemannianMetric_meridian_pullback {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (a : Compact.MeridianDomain p m) (v w : TangentSpace (Compact.meridianModel p m) a) :
    (riemannianMetric p m S hS).inner (Compact.meridianSphereMap S a)
      (mfderiv (Compact.meridianModel p m) (model p m) (Compact.meridianSphereMap S) a v)
      (mfderiv (Compact.meridianModel p m) (model p m) (Compact.meridianSphereMap S) a w) =
      v.1.1*w.1.1 + paperF (Compact.meridianRadius S a.1.1)^2 *
        Cartesian.roundBilinearForm a.2 v.2 w.2 +
      inner ℝ (Compact.hopfInclusionTangent a.1.2 v.1.2)
        (Compact.hopfInclusionTangent a.1.2 w.1.2) := by
  rw [riemannianMetric_inner]
  have hdiff := (Compact.meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := a) (by simp)
  have hinc := (Compact.inclusion_contMDiff p m).mdifferentiableAt
    (x := Compact.meridianSphereMap S a) (by simp)
  have hv := mvfderiv_comp_apply a hinc hdiff v
  have hw := mvfderiv_comp_apply a hinc hdiff w
  rw [← hv, ← hw]
  exact meridianAmbientMap_tensor_pairing hS.ne' a v w

 theorem meridianCurve_metric {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (z : HopfSphere m) (s : ℝ) (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    (riemannianMetric p m S hS).inner (meridianCurve (p := p) S z s)
      (mfderiv 𝓘(ℝ, ℝ) (model p m) (meridianCurve (p := p) S z) s t)
      (mfderiv 𝓘(ℝ, ℝ) (model p m) (meridianCurve (p := p) S z) s t) = (NormedSpace.fromTangentSpace s t) ^ 2 := by
  rw [meridianCurve_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (meridianParameter (p := p) z s)
    ((NormedSpace.fromTangentSpace s t, 0), 0) ((NormedSpace.fromTangentSpace s t, 0), 0)
  simpa [meridianCurve, meridianParameter, Cartesian.roundBilinearForm, hopfInclusionTangent, map_zero, zero_mul, mul_zero,
    zero_add, add_zero, pow_two] using h

 theorem meridianCurve_lipschitz {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith 1 (@meridianCurve p m S z) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Manifold p m) := pathMetricSpace_isRiemannian p m S hS
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((meridianCurve_contMDiff S z).of_le (by simp)) one_ne_zero
  intro s t
  simp only [NNReal.coe_one, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [(riemannianMetric p m S hS).norm_sq, meridianCurve_metric hS,
    norm_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace_apply, Real.norm_eq_abs, sq_abs]
  exact le_rfl

 theorem meridianCurve_isometry {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    Isometry (fun s : Set.Icc (0 : ℝ) (Real.pi * S) => @meridianCurve p m S z s) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro s t
  apply le_antisymm
  · simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using
      (meridianCurve_lipschitz (p := p) hS z).dist_le_mul (s : ℝ) (t : ℝ)
  · have h := (meridianProjection_lipschitz (p := p) (m := m) hS).dist_le_mul
      (meridianCurve (p := p) S z s) (meridianCurve (p := p) S z t)
    simpa only [meridianProjection_curve hS z s.property,
      meridianProjection_curve hS z t.property, NNReal.coe_one, one_mul, Subtype.dist_eq] using h

 theorem angularMap_metric {p m : ℕ} {S : ℝ} (hS : 0 < S) (s : ℝ)
    (z : HopfSphere m) (x : Cartesian.RoundSphere p) (v w : TangentSpace (𝓡 p) x) :
    (riemannianMetric p m S hS).inner (angularMap S s z x)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x v)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x w) =
      paperF (meridianRadius S s) ^ 2 * Cartesian.roundBilinearForm x v w := by
  rw [angularMap_mfderiv, angularMap_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (angularParameter s z x)
    ((0, 0), v) ((0, 0), w)
  simpa [angularMap, angularParameter, hopfInclusionTangent] using h

theorem hopfMap_metric {p m : ℕ} {S : ℝ} (hS : 0 < S) (s : ℝ)
    (x : Cartesian.RoundSphere p) (z : Compact.HopfSphere m) (v : TangentSpace (𝓡 (2*m+1)) z) :
    (riemannianMetric p m S hS).inner (Compact.hopfMap S s x z)
      (mfderiv (𝓡 (2*m+1)) (model p m) (Compact.hopfMap S s x) z v)
      (mfderiv (𝓡 (2*m+1)) (model p m) (Compact.hopfMap S s x) z v) = ‖v‖^2 := by
  rw [Compact.hopfMap_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (Compact.hopfParameter s x z)
    ((0,v),0) ((0,v),0)
  have hp : inner ℝ (Compact.hopfInclusionTangent z v) (Compact.hopfInclusionTangent z v) = ‖v‖^2 := by
    change inner ℝ (mvfderiv (𝓡 (2*m+1)) (Subtype.val : Compact.HopfSphere m → Compact.HopfAmbient m) z v)
      (mvfderiv (𝓡 (2*m+1)) (Subtype.val : Compact.HopfSphere m → Compact.HopfAmbient m) z v) = _
    exact (TauCeti.inner_tangentSpace_sphere z v v).symm.trans (real_inner_self_eq_norm_sq v)
  simpa only [Compact.hopfMap, Compact.hopfParameter, Cartesian.roundBilinearForm, ContinuousLinearMap.bilinearComp_apply, map_zero, inner_zero_left, inner_zero_right, zero_mul, mul_zero, zero_add, add_zero, hp] using h

 theorem angularMap_metric_le {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (s : ℝ)
    (z : HopfSphere m) (x : Cartesian.RoundSphere p) (v : TangentSpace (𝓡 p) x) :
    (riemannianMetric p m S (by linarith)).inner (angularMap S s z x)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x v)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x v) ≤ S * ‖v‖ ^ 2 := by
  rw [angularMap_metric, angularRound_diagonal]
  exact mul_le_mul_of_nonneg_right
    ((comparisonF_square_le_abs _).trans (comparisonRadius_abs_le (by linarith) s)) (sq_nonneg ‖v‖)

theorem hopfMap_metric_le {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (s : ℝ)
    (x : Cartesian.RoundSphere p) (z : Compact.HopfSphere m) (v : TangentSpace (𝓡 (2*m+1)) z) :
    (riemannianMetric p m S (by linarith)).inner (Compact.hopfMap S s x z)
      (mfderiv (𝓡 (2*m+1)) (model p m) (Compact.hopfMap S s x) z v)
      (mfderiv (𝓡 (2*m+1)) (model p m) (Compact.hopfMap S s x) z v) ≤ S*‖v‖^2 := by
  rw [hopfMap_metric]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg ‖v‖)]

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

def compactDistance {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) : ℝ :=
  @dist (Manifold p m) (pathMetricSpace p m S hS).toDist x y

 theorem same_meridian_fibre_distance {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (s : ℝ) (x y : Cartesian.RoundSphere p) (z w : HopfSphere m) :
    compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
      (meridianSphereMap S ((s, w), y)) ≤ 2 * Real.pi * Real.sqrt S := by
  have hA := angular_distance_le hp hS s z x y
  have hH := hopf_distance_le hS s y z w
  have hT := @dist_triangle (Manifold p m) (pathMetricSpace p m S (by linarith)).toPseudoMetricSpace
    (meridianSphereMap S ((s, z), x)) (meridianSphereMap S ((s, z), y))
    (meridianSphereMap S ((s, w), y))
  change compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
    (meridianSphereMap S ((s, z), y)) ≤ Real.pi * Real.sqrt S at hA
  change compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), y))
    (meridianSphereMap S ((s, w), y)) ≤ Real.pi * Real.sqrt S at hH
  change compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
    (meridianSphereMap S ((s, w), y)) ≤
      compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
        (meridianSphereMap S ((s, z), y)) +
      compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), y))
        (meridianSphereMap S ((s, w), y)) at hT
  linarith


end
end RicciVerification.Comparison
