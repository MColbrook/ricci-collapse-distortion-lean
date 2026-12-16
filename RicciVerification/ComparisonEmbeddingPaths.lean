module

public import RicciVerification.ComparisonFiberGeometry

/-! Actual unit-speed meridian rays at arbitrary angular direction and
sharp angle-based fibre bounds for the comparison metric. The ray
parameter/differentiation proof is adapted from CompactMeridianIsometry,
using only metric-independent maps; every metric here is k_S. -/
@[expose] public section
open Bundle TauCeti.Manifold InnerProductGeometry
open scoped BigOperators Bundle ContDiff Manifold Topology NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

 def rayParameter {p m : ℕ} (z : HopfSphere m) (x : Cartesian.RoundSphere p) (s : ℝ) : MeridianDomain p m :=
  ((s, z), x)

 theorem rayParameter_contMDiff {p m : ℕ} (z : HopfSphere m) (x : Cartesian.RoundSphere p) :
    ContMDiff 𝓘(ℝ, ℝ) (meridianModel p m) ∞ (@rayParameter p m z x) :=
  (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const

 theorem rayParameter_mfderiv {p m : ℕ} (z : HopfSphere m) (x : Cartesian.RoundSphere p) (s : ℝ)
    (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    mfderiv 𝓘(ℝ, ℝ) (meridianModel p m) (rayParameter (p := p) z x) s t = ((NormedSpace.fromTangentSpace s t, 0), 0) := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (meridianBaseModel m)
      (fun r : ℝ => (r, z)) s := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h₂ := h₁.mfderiv_prodMk_apply
    (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 p) (c := x)) t
  have h₃ := (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := s)).mfderiv_prodMk_apply
    (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 (2 * m + 1)) (c := z)) t
  calc
    _ = (mfderiv 𝓘(ℝ, ℝ) (meridianBaseModel m) (fun r : ℝ => (r, z)) s t,
        mfderiv 𝓘(ℝ, ℝ) (𝓡 p) (fun _ : ℝ => x) s t) := h₂
    _ = _ := by
      apply Prod.ext
      · convert! h₃ using 1 <;> simp [mfderiv_id, mfderiv_const, NormedSpace.fromTangentSpace_apply]
      · rw [mfderiv_const]
        rfl
 def rayCurve {p m : ℕ} (S : ℝ) (z : HopfSphere m) (x : Cartesian.RoundSphere p) (s : ℝ) : Manifold p m :=
  meridianSphereMap S (rayParameter (p := p) z x s)

 theorem rayCurve_contMDiff {p m : ℕ} (S : ℝ) (z : HopfSphere m) (x : Cartesian.RoundSphere p) :
    ContMDiff 𝓘(ℝ, ℝ) (model p m) ∞ (@rayCurve p m S z x) :=
  (meridianSphereMap_contMDiff p m S).comp (rayParameter_contMDiff z x)

 theorem rayCurve_mfderiv {p m : ℕ} (S : ℝ) (z : HopfSphere m) (x : Cartesian.RoundSphere p) (s : ℝ)
    (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    mfderiv 𝓘(ℝ, ℝ) (model p m) (rayCurve (p := p) S z x) s t =
      mfderiv (meridianModel p m) (model p m) (meridianSphereMap S)
        (rayParameter (p := p) z x s) ((NormedSpace.fromTangentSpace s t, 0), 0) := by
  have hc := mfderiv_comp_apply s
    ((meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := rayParameter (p := p) z x s) (by simp))
    ((rayParameter_contMDiff z x).mdifferentiableAt (x := s) (by simp)) t
  rw [rayParameter_mfderiv] at hc
  exact hc

 theorem rayCurve_metric {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (z : HopfSphere m) (x : Cartesian.RoundSphere p) (s : ℝ) (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    (riemannianMetric p m S hS).inner (rayCurve (p := p) S z x s)
      (mfderiv 𝓘(ℝ, ℝ) (model p m) (rayCurve (p := p) S z x) s t)
      (mfderiv 𝓘(ℝ, ℝ) (model p m) (rayCurve (p := p) S z x) s t) = (NormedSpace.fromTangentSpace s t) ^ 2 := by
  rw [rayCurve_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (rayParameter (p := p) z x s)
    ((NormedSpace.fromTangentSpace s t, 0), 0) ((NormedSpace.fromTangentSpace s t, 0), 0)
  simpa [rayCurve, rayParameter, Cartesian.roundBilinearForm, hopfInclusionTangent, map_zero, zero_mul, mul_zero,
    zero_add, add_zero, pow_two] using h

 theorem rayCurve_lipschitz {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m) (x : Cartesian.RoundSphere p) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith 1 (@rayCurve p m S z x) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Manifold p m) := pathMetricSpace_isRiemannian p m S hS
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((rayCurve_contMDiff S z x).of_le (by simp)) one_ne_zero
  intro s t
  simp only [NNReal.coe_one, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [(riemannianMetric p m S hS).norm_sq, rayCurve_metric hS,
    norm_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace_apply, Real.norm_eq_abs, sq_abs]
  exact le_rfl


theorem embedding_sphere_image_distance_le_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n+1)] (hn : n ≠ 0)
    {p m : ℕ} {S C : ℝ} (hS : 0 < S) (hC : 0 < C)
    (f : Metric.sphere (0 : E) 1 → Manifold p m)
    (hf : ContMDiff (𝓡 n) (model p m) 1 f)
    (hmetric : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      (riemannianMetric p m S hS).inner (f x)
        (mfderiv (𝓡 n) (model p m) f x v) (mfderiv (𝓡 n) (model p m) f x v) ≤ C ^ 2 * ‖v‖ ^ 2)
    (x y : Metric.sphere (0 : E) 1) :
    compactDistance hS (f x) (f y) ≤ C * angle (x : E) (y : E) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  let Cnn : ℝ≥0 := ⟨C,hC.le⟩
  have hC0 : Cnn ≠ 0 := by
    intro h
    have hc := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact hC.ne' hc
  have hnrm : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      ‖mfderiv (𝓡 n) (model p m) f x v‖ ≤ Cnn*‖v‖ := by
    intro x v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [(riemannianMetric p m S hS).norm_sq,mul_pow]
    exact hmetric x v
  have hd := TauCeti.Manifold.riemannianEDist_le_mul hf hC0 hnrm x y
  rw [TauCeti.riemannianEDist_sphere hn] at hd
  have hc : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hc,← ENNReal.ofReal_mul hC.le] at hd
  have he : @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist (f x) (f y) ≤
      ENNReal.ofReal (C * angle (x : E) (y : E)) := by
    rw [pathMetricSpace_edist_eq]
    exact hd
  rw [@edist_dist (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (angle_nonneg _ _))).mp he

theorem embedding_angular_distance_le_angle {p m : ℕ} (hp : p ≠ 0) {S s : ℝ} (hS : 0 < S)
    (hs : s ∈ Set.Ioo 0 (Real.pi*S)) (z : HopfSphere m) (x y : Cartesian.RoundSphere p) :
    compactDistance hS (angularMap S s z x) (angularMap S s z y) ≤
      paperF (meridianRadius S s)*angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) := by
  have hF : 0 < paperF (meridianRadius S s) :=
    paperF_pos (mul_pos hS (Compact.meridian_sin_pos hS hs))
  apply embedding_sphere_image_distance_le_angle hp hS hF (angularMap S s z)
    ((angularMap_contMDiff S s z).of_le (by simp))
  intro x v
  rw [angularMap_metric]
  have hr : Cartesian.roundBilinearForm x v v = ‖v‖^2 :=
    (TauCeti.inner_tangentSpace_sphere x v v).symm.trans (real_inner_self_eq_norm_sq v)
  rw [hr]

end
end RicciVerification.Comparison
