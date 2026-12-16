module

public import RicciVerification.MetricVolume
import Mathlib.MeasureTheory.Measure.Prod

/-! Total volume of actual supplied product metrics. The bundle equality
and product-volume bridge adapt the pinned Tau Ceti product/warped-volume
proofs (The Tau Ceti contributors, Apache-2.0; LICENSES/Apache-2.0.txt). -/
@[expose] public section
open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [RegularSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [RegularSpace N] [CompactSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N]

 theorem metricVolume_prod
    (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) :
    metricVolume (g₁.prodTangentSpace g₂) = metricVolume g₁ * metricVolume g₂ := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g₂.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g₁.toContinuousRiemannianMetric
  letI : IsContinuousRiemannianBundle F (TangentSpace J : N → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g₂.toContinuousRiemannianMetric
  have hb : (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ :
      RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
    apply congrArg RiemannianBundle.mk
    rw [riemannianBundleProd_g, ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric]
    rfl
  have hvol := TauCeti.riemannianVolume_eq_of_riemannianBundle_eq
    (I := I.prod J) (M := M × N)
    (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩) hb
    (Bundle.instIsContinuousRiemannianBundle (g₁.prodTangentSpace g₂).toContinuousRiemannianMetric)
  rw [metricVolume_eq_base (g₁.prodTangentSpace g₂), metricVolume_eq_base g₁, metricVolume_eq_base g₂]
  simp only [TauCeti.riemannianTotalVolume_def]
  rw [hvol, TauCeti.riemannianVolume_prod]
  simp [Measure.real, Measure.prod_apply, mul_comm]

#print axioms metricVolume_prod

end
end RicciVerification.Geometry
