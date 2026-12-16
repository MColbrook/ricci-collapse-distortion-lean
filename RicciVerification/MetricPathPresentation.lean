module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-! Ordinary intrinsic path metrics for explicitly supplied smooth metrics.
The canonical construction retains the original topology definitionally. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

@[instance_reducible] def pathMetric
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : MetricSpace M :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  TauCeti.MetricSpace.ofRiemannianMetric I M

theorem pathMetric_topology
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    (pathMetric g).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) := rfl

theorem pathMetric_isRiemannian
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : PseudoEMetricSpace M := (pathMetric g).toPseudoEMetricSpace
    IsRiemannianManifold I M := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : PseudoEMetricSpace M := (pathMetric g).toPseudoEMetricSpace
  exact ⟨fun _ _ => rfl⟩

theorem pathMetric_complete [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    @CompleteSpace M (pathMetric g).toUniformSpace := by
  letI : MetricSpace M := pathMetric g
  letI : CompactSpace M := inferInstance
  infer_instance

end
end RicciVerification.Geometry
