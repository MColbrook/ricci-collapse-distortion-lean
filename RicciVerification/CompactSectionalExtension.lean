module

public import RicciVerification.MetricSectional
public import RicciVerification.CompactRicciExtension

/-! Genuine curvature-numerator continuity extends nonnegative sectional
curvature through the two collapsed poles, on globally spanning native
sphere tangent fields. No sectional conclusion is assumed at the poles. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

variable {p m : ℕ}
  (g : ContMDiffRiemannianMetric (model p m) ∞ (TangentModel p m)
    (fun q : Manifold p m => TangentSpace (model p m) q))

theorem curvatureNumerator_nonneg_extension
    (haway : ∀ q : Manifold p m, AwayFromPoles q →
      ∀ u v : TangentSpace (model p m) q, 0 ≤ Geometry.metricCurvatureNumerator g q u v) :
    ∀ q : Manifold p m, ∀ u v : TangentSpace (model p m) q,
      0 ≤ Geometry.metricCurvatureNumerator g q u v := by
  intro q u v
  let U := projectedTangentField (mvfderiv (model p m) inclusion q u)
  let V := projectedTangentField (mvfderiv (model p m) inclusion q v)
  have hc : Continuous (fun x => Geometry.metricCurvatureNumerator g x (U x) (V x)) :=
    Geometry.metricCurvatureNumerator_continuous g
      (projectedTangentField_contMDiff _) (projectedTangentField_contMDiff _)
  have hclosed : IsClosed {x : Manifold p m | 0 ≤ Geometry.metricCurvatureNumerator g x (U x) (V x)} :=
    isClosed_le continuous_const hc
  have hsub : {x : Manifold p m | AwayFromPoles x} ⊆
      {x : Manifold p m | 0 ≤ Geometry.metricCurvatureNumerator g x (U x) (V x)} :=
    fun x hx => haway x hx (U x) (V x)
  have h := (closure_minimal hsub hclosed) (awayFromPoles_dense p m q)
  have hu : U q = u := projectedTangentField_spans q u
  have hv : V q = v := projectedTangentField_spans q v
  simpa only [Set.mem_setOf_eq,hu,hv] using h

end
end RicciVerification.Compact
