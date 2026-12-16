module

public import RicciVerification.CompactNormalizedGH
public import RicciVerification.MetricRescaleDiameter
import Mathlib.Tactic.Linarith

/-! Diameter-one normalization, completeness and standard filter convergence
for the actual compact path metrics. -/
@[expose] public section
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension
attribute [local instance] compactManifoldNonempty compactUnitIntervalNonempty

 theorem normalizedMetricSpace_diam (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    @Metric.diam (Manifold p m) (normalizedMetricSpace p m S hS).toPseudoMetricSpace
      Set.univ = 1 := by
  have hc : @CompactSpace (Manifold p m)
      (pathMetricSpace p m S hS).toUniformSpace.toTopologicalSpace := inferInstance
  change @Metric.diam (Manifold p m)
    (Geometry.dividedMetric (pathMetricSpace p m S hS)
      (compactDiameter (p := p) (m := m) hS)
      (compactDiameter_pos (p := p) (m := m) hS)).toPseudoMetricSpace Set.univ = 1
  rw [Geometry.dividedMetric_diam_univ]
  · exact div_self (compactDiameter_pos (p := p) (m := m) hS).ne'
  · exact hc

 theorem normalizedMetricSpace_complete (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    @CompleteSpace (Manifold p m) (normalizedMetricSpace p m S hS).toUniformSpace := by
  letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hS
  letI : CompactSpace (Manifold p m) := inferInstance
  infer_instance

 theorem normalizedGHDistance_nonneg (p m : ℕ) (S : ℝ) :
    0 ≤ normalizedGHDistance p m S := by
  unfold normalizedGHDistance
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- Canonical GH convergence as a filter limit for the actual diameter-one
metrics, with every source parameter retained. -/
 theorem normalizedGHDistance_tendsto (p m : ℕ) (hp : p ≠ 0) :
    Filter.Tendsto (normalizedGHDistance p m) Filter.atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨S₀, hS₀, hb⟩ := normalized_GH_converges p m hp (ε / 2) (by linarith)
  refine ⟨S₀, ?_⟩
  intro S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (normalizedGHDistance_nonneg p m S)]
  exact (hb S hS).trans_lt (by linarith)

#print axioms normalizedMetricSpace_diam
#print axioms normalizedMetricSpace_complete
#print axioms normalizedGHDistance_nonneg
#print axioms normalizedGHDistance_tendsto

end
end RicciVerification.Compact
