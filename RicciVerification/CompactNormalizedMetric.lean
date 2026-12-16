module

public import RicciVerification.CompactNormalizedRicci
public import RicciVerification.MetricRescalingCompatibility

/-! The diameter-normalized smooth metric and diameter-divided ordinary
path metric are genuinely compatible, with the original canonical topology.
This links the checked normalized Ricci, diameter and GH assertions to the
same Riemannian manifold. -/

@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

theorem normalizedMetricSpace_isRiemannian (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
      ⟨(normalizedRiemannianMetric p m S hS).toRiemannianMetric⟩
    letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toPseudoEMetricSpace
    IsRiemannianManifold (model p m) (Manifold p m) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  have h := MetricScaling.dividedMetric_isRiemannian (riemannianMetric p m S hS)
    (pathMetricSpace_isRiemannian p m S hS)
    (compactDiameter_pos (p := p) (m := m) (S := S) hS)
  exact h

#print axioms normalizedMetricSpace_isRiemannian
#print axioms normalizedRiemannianMetric_ricci_lower
#print axioms normalizedMetricSpace_diam
#print axioms normalizedMetricSpace_complete
#print axioms normalizedGHDistance_tendsto

end
end RicciVerification.Compact
