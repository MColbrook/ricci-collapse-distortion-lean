module

public import RicciVerification.MetricVolume
import Mathlib.Tactic.Ring

/-! Exact total-volume scaling by a positive constant length factor. -/
@[expose] public section
open Bundle TauCeti
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [RegularSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]

 theorem metricVolume_rescale_sq
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {c : ℝ} (hc : 0 < c) :
    metricVolume (MetricScaling.rescale g (c^2) (sq_pos_of_pos hc)) =
      c ^ Module.finrank ℝ E * metricVolume g := by
  rw [metricVolume_rescale]
  congr 1
  rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
    ← Real.rpow_natCast c (Module.finrank ℝ E)]
  congr 1
  ring

#print axioms metricVolume_rescale_sq

end
end RicciVerification.Geometry
