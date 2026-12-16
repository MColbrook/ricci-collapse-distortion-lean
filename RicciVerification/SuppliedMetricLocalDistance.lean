module

public import RicciVerification.MetricLocalInverseDistance
public import RicciVerification.MetricRescaling
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance

/-! Supplied-metric compact-ball comparison. The two native tangent norms
live on separate canonical `WithMetric` copies. The ambient lower bound
uses the pinned Tau Ceti compact-ball first-exit theorem; it is not inferred
from a local isometry. The elementary copy-norm calculation follows the
Tau Ceti contributors' WithMetric.Distance private comparison proof
(Apache-2.0, pinned c7c4564a2d2b8569c6b0b754ab2de02515355909). -/
@[expose] public section
open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]

 theorem metricCopy_native_norm_bounds
    (g0 g1 : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {C : ℝ≥0} (q : TauCeti.WithMetric g0)
    (hbound : ∀ v : TangentSpace I q.ofWithMetric,
      g1.inner q.ofWithMetric v v≤(C : ℝ)^2*g0.inner q.ofWithMetric v v ∧
      g0.inner q.ofWithMetric v v≤(C : ℝ)^2*g1.inner q.ofWithMetric v v)
    (v : TangentSpace I q) :
    ‖mfderiv I I (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1) q v‖≤C*‖v‖ ∧
    ‖v‖≤C*‖mfderiv I I (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1) q v‖ := by
  have hs : ‖v‖^2=g0.inner q.ofWithMetric v v := by
    rw [←real_inner_self_eq_norm_sq,TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  have ht : ‖mfderiv I I (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1) q v‖^2=
      g1.inner q.ofWithMetric v v := by
    rw [←real_inner_self_eq_norm_sq,TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have hd := DFunLike.congr_fun
      (TauCeti.WithMetric.mfderiv_diffeomorphWithMetric g1 1 q) v
    rw [hd,TauCeti.WithMetric.diffeomorphWithMetric_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric]
    rfl
  have hb := hbound v
  rw [←hs,←ht] at hb
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))).mp
    simpa only [mul_pow] using hb.1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))).mp
    simpa only [mul_pow] using hb.2

 theorem suppliedMetric_ambient_edist_two_sided
    (g0 g1 : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {p y : M} {R : ℝ≥0∞} {C : ℝ≥0} (hC : C≠0)
    (hcompact : IsCompact {x : M | MetricScaling.intrinsicEDist g0 p x≤R})
    (hbound : ∀ x : M,MetricScaling.intrinsicEDist g0 p x<R → ∀ v : TangentSpace I x,
      g1.inner x v v≤(C : ℝ)^2*g0.inner x v v ∧
      g0.inner x v v≤(C : ℝ)^2*g1.inner x v v)
    (hy : MetricScaling.intrinsicEDist g0 p y<R)
    (hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*MetricScaling.intrinsicEDist g0 p y)<R) :
    MetricScaling.intrinsicEDist g1 p y≤(C : ℝ≥0∞)*MetricScaling.intrinsicEDist g0 p y ∧
    MetricScaling.intrinsicEDist g0 p y≤(C : ℝ≥0∞)*MetricScaling.intrinsicEDist g1 p y := by
  letI : PseudoEMetricSpace (TauCeti.WithMetric g0) := .ofRiemannianMetric I (TauCeti.WithMetric g0)
  letI : PseudoEMetricSpace (TauCeti.WithMetric g1) := .ofRiemannianMetric I (TauCeti.WithMetric g1)
  have he0 (x y : M) : edist (TauCeti.WithMetric.toWithMetric g0 x) (TauCeti.WithMetric.toWithMetric g0 y)=
      MetricScaling.intrinsicEDist g0 x y := by
    rw [IsRiemannianManifold.out (I := I),ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq]
    rfl
  have he1 (x y : M) : edist (TauCeti.WithMetric.toWithMetric g1 x) (TauCeti.WithMetric.toWithMetric g1 y)=
      MetricScaling.intrinsicEDist g1 x y := by
    rw [IsRiemannianManifold.out (I := I),ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq]
    rfl
  have hc : IsCompact (Metric.closedEBall (TauCeti.WithMetric.toWithMetric g0 p) R) := by
    have hset : Metric.closedEBall (TauCeti.WithMetric.toWithMetric g0 p) R=
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g0 → M)⁻¹'
          {x : M | MetricScaling.intrinsicEDist g0 p x≤R} := by
      ext z
      rw [Metric.mem_closedEBall']
      conv_lhs => rw [←TauCeti.WithMetric.toWithMetric_ofWithMetric (g := g0) z]
      rw [he0]
      rfl
    rw [hset]
    simpa only [TauCeti.WithMetric.coe_homeomorph] using
      (TauCeti.WithMetric.homeomorph g0).isCompact_preimage.mpr hcompact
  have hn (z : TauCeti.WithMetric g0)
      (hz : z∈Metric.eball (TauCeti.WithMetric.toWithMetric g0 p) R) (v : TangentSpace I z) :=
    metricCopy_native_norm_bounds g0 g1 z (hbound z.ofWithMetric (by
      rw [Metric.mem_eball'] at hz
      conv at hz => lhs;rw [←TauCeti.WithMetric.toWithMetric_ofWithMetric (g := g0) z]
      simpa only [he0] using hz)) v
  have h := ambient_edist_two_sided_on_compact_eball
    (f := TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1)
    (p := TauCeti.WithMetric.toWithMetric g0 p) (y := TauCeti.WithMetric.toWithMetric g0 y)
    (R := R) (C := C)
    (fun z => (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1).isLocalDiffeomorph z.val)
    (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1).injective.injOn hC hc
    (fun z hz v => (hn z hz v).1) (fun z hz v => (hn z hz v).2)
    (Metric.mem_eball'.mpr (by simpa only [he0] using hy))
    (by simpa only [he0] using hgap)
  simpa only [TauCeti.WithMetric.diffeomorphWithMetric_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric,he0,he1] using h

#print axioms metricCopy_native_norm_bounds
#print axioms suppliedMetric_ambient_edist_two_sided
end
end RicciVerification.Geometry