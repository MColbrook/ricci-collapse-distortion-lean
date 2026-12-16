module

public import RicciVerification.SuppliedMetricLocalDistance

/-! Supplied-metric ball inclusion from genuine compact-ball first exit.
The canonical identification between the two metric copies is globally
injective, so a target point in a small intrinsic ball has a unique
preimage in the controlled source ball. No source-ball membership or
ambient lower distance conclusion is assumed. -/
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

 theorem metricCopy_native_norm_lower
    (g0 g1 : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {C : ℝ≥0} (q : TauCeti.WithMetric g0)
    (hbound : ∀v : TangentSpace I q.ofWithMetric,
      g0.inner q.ofWithMetric v v≤(C : ℝ)^2*g1.inner q.ofWithMetric v v)
    (v : TangentSpace I q) :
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
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))).mp
  rw [mul_pow,hs,ht]
  exact hbound v

 theorem suppliedMetric_edist_le_of_small_target
    (g0 g1 : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {p y : M} {R r : ℝ≥0∞} {C : ℝ≥0} (hC : C≠0)
    (hcompact : IsCompact {x : M | MetricScaling.intrinsicEDist g0 p x≤R})
    (hbound : ∀x : M,MetricScaling.intrinsicEDist g0 p x<R → ∀v : TangentSpace I x,
      g0.inner x v v≤(C : ℝ)^2*g1.inner x v v)
    (hgap : (C : ℝ≥0∞)*r≤R) (hy : MetricScaling.intrinsicEDist g1 p y<r) :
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
    metricCopy_native_norm_lower g0 g1 z (hbound z.ofWithMetric (by
      rw [Metric.mem_eball'] at hz
      conv at hz => lhs;rw [←TauCeti.WithMetric.toWithMetric_ofWithMetric (g := g0) z]
      simpa only [he0] using hz)) v
  have hloc : IsLocalDiffeomorphOn I I 1
      (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1)
      (Metric.closedEBall (TauCeti.WithMetric.toWithMetric g0 p) R) :=
    fun z => (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1).isLocalDiffeomorph z.val
  have ht : TauCeti.WithMetric.toWithMetric g1 y∈
      Metric.eball ((TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1)
        (TauCeti.WithMetric.toWithMetric g0 p)) r := by
    rw [Metric.mem_eball',TauCeti.WithMetric.diffeomorphWithMetric_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric,he1]
    exact hy
  obtain ⟨z,hz,hzy,hzd⟩ := hloc.exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv
    (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1).injective.injOn hC hc hgap hn ht
  have htarget : (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1)
      (TauCeti.WithMetric.toWithMetric g0 y)=TauCeti.WithMetric.toWithMetric g1 y := by
    rw [TauCeti.WithMetric.diffeomorphWithMetric_apply,TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hz' : z=TauCeti.WithMetric.toWithMetric g0 y :=
    (TauCeti.WithMetric.diffeomorphWithMetric g0 g1 1).injective (hzy.trans htarget.symm)
  simpa only [hz',he0,he1,TauCeti.WithMetric.diffeomorphWithMetric_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric] using hzd

#print axioms metricCopy_native_norm_lower
#print axioms suppliedMetric_edist_le_of_small_target
end
end RicciVerification.Geometry