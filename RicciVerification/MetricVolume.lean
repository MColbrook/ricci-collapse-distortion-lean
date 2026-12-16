module

public import RicciVerification.MetricRescaling
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume

/-! Actual total volume of an explicitly supplied compact Riemannian metric.
The density comparison and conformal change formulas are reused from the
pinned Tau Ceti library, The Tau Ceti contributors, Apache-2.0. -/
@[expose] public section
open Bundle MeasureTheory TauCeti TauCeti.WithMetric
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [RegularSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]

def metricVolume (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : ℝ :=
  TauCeti.riemannianTotalVolume I (WithMetric g)

 theorem metricVolume_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    0 ≤ metricVolume g := TauCeti.riemannianTotalVolume_nonneg

 theorem metricVolume_eq_base
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    metricVolume g =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
         Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       TauCeti.riemannianTotalVolume I M) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have h := TauCeti.WithMetric.integral_comp_ofWithMetric g (fun _ : M => (1 : ℝ))
  rw [TauCeti.integral_const_riemannianVolume, TauCeti.integral_const_riemannianVolume] at h
  simpa only [metricVolume, one_mul] using h

 theorem metricVolume_le_of_inner_le
    (g g' : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ c^2 * g.inner x v v) :
    metricVolume g' ≤ c ^ Module.finrank ℝ E * metricVolume g := by
  rw [metricVolume, g.riemannianTotalVolume_eq_integral_relativeVolumeDensity g']
  apply TauCeti.integral_le_mul_riemannianTotalVolume
  · intro x
    exact g.relativeVolumeDensity_nonneg g' x.ofWithMetric
  · intro x
    exact g.relativeVolumeDensity_le_pow_of_inner_le g' hc (h x.ofWithMetric)

 theorem metricVolume_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {c : ℝ} (hc : 0 < c) :
    metricVolume (MetricScaling.rescale g c hc) =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) * metricVolume g := by
  unfold metricVolume MetricScaling.rescale
  rw [TauCeti.WithMetric.riemannianTotalVolume_rescale]
  exact TauCeti.integral_const_riemannianVolume _

#print axioms metricVolume_eq_base
#print axioms metricVolume_le_of_inner_le
#print axioms metricVolume_rescale

end
end RicciVerification.Geometry
