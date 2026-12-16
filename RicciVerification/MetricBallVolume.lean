module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.GeodesicSpheres
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import Mathlib.MeasureTheory.Measure.Basic

/-! Diameter-radius balls have full volume in a complete smooth
Riemannian manifold. The only possible omitted points lie on one
positive-radius geodesic sphere. Nullity of that sphere reuses the
canonical proof by Axel Delaval, Zhiyuan Zhang and Leheng Chen in the
pinned Tau Ceti library (Apache-2.0). This is an alternative to the
Bishop--Gromov step in the paper's volume corollary; no comparison
or volume lower bound is assumed. -/
@[expose] public section
open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.Geometry
noncomputable section

/-- The measure-theoretic step needs only a null boundary sphere. -/
theorem measure_ball_eq_univ_of_dist_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (p : X) (r : ℝ)
    (hbound : ∀ x, dist x p ≤ r) (hnull : μ (Metric.sphere p r) = 0) :
    μ (Metric.ball p r) = μ Set.univ := by
  have hsub : (Metric.ball p r)ᶜ ⊆ Metric.sphere p r := by
    intro x hx
    exact Metric.mem_sphere.mpr (le_antisymm (hbound x) (le_of_not_gt hx))
  have hzero : μ (Metric.ball p r)ᶜ = 0 := measure_mono_null hsub hnull
  have hae : ∀ᵐ x ∂μ, x ∈ Metric.ball p r := mem_ae_iff.mpr hzero
  exact measure_congr (hae.mono (fun _ hx => by simp only [hx,mem_univ]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

local instance continuousBundle : IsContinuousRiemannianBundle E
    (fun x : M => TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- Actual open diameter-radius balls have the total canonical volume. -/
theorem riemannianVolume_ball_eq_univ (p : M) {r : ℝ} (hr : 0 < r)
    (hbound : ∀ x, dist x p ≤ r) :
    TauCeti.riemannianVolume I M (Metric.ball p r) = TauCeti.riemannianVolume I M Set.univ :=
  measure_ball_eq_univ_of_dist_le _ p r hbound
    (TauCeti.riemannianVolume_sphere_eq_zero_of_completeSpace (I := I) p hr)

theorem riemannianVolume_ball_real_eq_total [CompactSpace M]
    (p : M) {r : ℝ} (hr : 0 < r) (hbound : ∀ x, dist x p ≤ r) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p r) =
      TauCeti.riemannianTotalVolume I M := by
  rw [TauCeti.riemannianTotalVolume_def]
  exact congrArg ENNReal.toReal (riemannianVolume_ball_eq_univ p hr hbound)

#print axioms measure_ball_eq_univ_of_dist_le
#print axioms riemannianVolume_ball_eq_univ
#print axioms riemannianVolume_ball_real_eq_total

end
end RicciVerification.Geometry
