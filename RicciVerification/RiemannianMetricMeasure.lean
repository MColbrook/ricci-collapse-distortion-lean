module

public import RicciVerification.MetricProductVolume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-! Volume measures for explicitly supplied metrics, also on noncompact open
charts. Thin wrappers around the pinned Tau Ceti WithMetric, product,
restriction, nullity and image-volume proofs (The Tau Ceti contributors;
Axel Delaval, Zhiyuan Zhang and Leheng Chen, Apache 2.0). No finite-volume
or compactness hypothesis is introduced when comparing chart measures. -/
@[expose] public section
open Bundle MeasureTheory TauCeti TauCeti.Manifold Set
open scoped ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1400000
namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

 def metricMeasure (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : Measure M :=
  (riemannianVolume I (WithMetric g)).map WithMetric.ofWithMetric

 theorem metricMeasure_eq_base
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    metricMeasure g =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
         Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       riemannianVolume I M) :=
  (WithMetric.measurePreserving_ofWithMetric g).map_eq

 theorem metricMeasure_apply
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {s : Set M} (hs : MeasurableSet s) :
    metricMeasure g s = riemannianVolume I (WithMetric g) (WithMetric.ofWithMetric ⁻¹' s) := by
  exact Measure.map_apply (WithMetric.measurableEmbedding_ofWithMetric g).measurable hs

 theorem metricMeasure_le_of_inner_le
    (g g' : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {s : Set M} (hs : MeasurableSet s) {c : ℝ} (hc : 0≤c)
    (h : ∀x∈s,∀v : TangentSpace I x,g'.inner x v v≤c^2*g.inner x v v) :
    metricMeasure g' s ≤ ENNReal.ofReal c ^ Module.finrank ℝ E * metricMeasure g s := by
  rw [metricMeasure_apply g' hs,metricMeasure_apply g hs]
  exact g.riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le g' hs hc h

 theorem metricMeasure_singleton [Nontrivial E]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (q : M) :
    metricMeasure g {q}=0 := by
  rw [metricMeasure_eq_base]
  exact measure_singleton q

 theorem metricMeasure_restrictOpen
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (U : TopologicalSpace.Opens M) :
    metricMeasure (g.restrictOpenTangentSpace U) = (metricMeasure g).comap (Subtype.val : U → M) := by
  rw [metricMeasure_eq_base,metricMeasure_eq_base]
  exact g.riemannianVolume_restrictOpenTangentSpace U

 variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

 theorem metricMeasure_prod
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (h : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) :
    metricMeasure (g.prodTangentSpace h) = (metricMeasure g).prod (metricMeasure h) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨h.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  letI : IsContinuousRiemannianBundle F (TangentSpace J : N → Type _) :=
    Bundle.instIsContinuousRiemannianBundle h.toContinuousRiemannianMetric
  have hb : (⟨(g.prodTangentSpace h).toRiemannianMetric⟩ :
      RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
    apply congrArg RiemannianBundle.mk
    rw [riemannianBundleProd_g,ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric]
    rfl
  have hv := TauCeti.riemannianVolume_eq_of_riemannianBundle_eq
    (I := I.prod J) (M := M × N) (⟨(g.prodTangentSpace h).toRiemannianMetric⟩) hb
    (Bundle.instIsContinuousRiemannianBundle (g.prodTangentSpace h).toContinuousRiemannianMetric)
  rw [metricMeasure_eq_base,metricMeasure_eq_base g,metricMeasure_eq_base h,hv]
  exact TauCeti.riemannianVolume_prod

 theorem metricMeasure_image_pullback
    (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hi : ∀x,Function.Injective (mfderiv I J f x))
    {s : Set M} (hs : MeasurableSet s) (hinj : Set.InjOn f s)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    metricMeasure g (f '' s) = metricMeasure (g.pullback f (by simpa using hf) hi) s := by
  let gp := g.pullback f (by simpa using hf) hi
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gp.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle gp.toContinuousRiemannianMetric
  letI : IsContinuousRiemannianBundle F (TangentSpace J : N → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [metricMeasure_eq_base,metricMeasure_eq_base]
  apply TauCeti.riemannianVolume_image_of_inner_mfderiv hs hinj _ hdim
  intro x hx v w
  change g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = gp.inner x v w
  dsimp only [gp]
  rw [ContMDiffRiemannianMetric.pullback_inner]

 theorem metricVolume_eq_metricMeasure [T2Space M] [RegularSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    metricVolume g = (metricMeasure g).real univ := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [metricVolume_eq_base,metricMeasure_eq_base]
  exact TauCeti.riemannianTotalVolume_def

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.metricMeasure
#print axioms RicciVerification.Geometry.metricMeasure_eq_base
#print axioms RicciVerification.Geometry.metricMeasure_apply
#print axioms RicciVerification.Geometry.metricMeasure_le_of_inner_le
#print axioms RicciVerification.Geometry.metricMeasure_singleton
#print axioms RicciVerification.Geometry.metricMeasure_restrictOpen
#print axioms RicciVerification.Geometry.metricMeasure_prod
#print axioms RicciVerification.Geometry.metricMeasure_image_pullback
#print axioms RicciVerification.Geometry.metricVolume_eq_metricMeasure
