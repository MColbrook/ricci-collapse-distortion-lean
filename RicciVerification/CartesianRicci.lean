module

public import RicciVerification.AxisExtension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
Continuity of the actual Cartesian Ricci tensor. The tensor is the canonical
Ricci trace of the Levi-Civita connection of the constructed smooth metric;
no coefficient formula is used as its definition. The connection regularity
and Ricci continuity theorems are reused from the pinned Tau Ceti dependency
(Apache-2.0, The Tau Ceti contributors).
-/

@[expose] public section

open Bundle Manifold
open scoped ContDiff Manifold Bundle

namespace RicciVerification.Cartesian
noncomputable section

@[instance_reducible] def ricciRiemannianBundle (p m : ℕ) :
    RiemannianBundle (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
  ⟨(riemannianMetric p m).toRiemannianMetric⟩

attribute [local instance] ricciRiemannianBundle

local instance ricciMetricSmooth (p m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric p m)

local instance ricciMetricSmoothOne (p m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space p m) 1 (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) := by
  haveI := ricciMetricSmooth p m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- Actual Ricci on a vector in global Cartesian coordinates. -/
def ricciQuadratic {p m : ℕ} (q v : Space p m) : ℝ :=
  (riemannianMetric p m).ricciTensor q
    ((tangentSpaceCastModel 𝓘(ℝ, Space p m) q).symm v)
    ((tangentSpaceCastModel 𝓘(ℝ, Space p m) q).symm v)

theorem contMDiff_constantTangent {p m : ℕ} (v : Space p m) :
    ContMDiff 𝓘(ℝ, Space p m) 𝓘(ℝ, Space p m).tangent ∞
      (fun q : Space p m =>
        (⟨q, (tangentSpaceCastModel 𝓘(ℝ, Space p m) q).symm v⟩ :
          TangentBundle 𝓘(ℝ, Space p m) (Space p m))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

theorem ricciQuadratic_continuous {p m : ℕ} (v : Space p m) :
    Continuous (fun q : Space p m => ricciQuadratic q v) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hv := (contMDiff_constantTangent v).contMDiffAt (x := q)
  have h := (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Space p m)
    (Space p m)).contMDiffAt_ricciTensor_apply hv hv
  simpa only [ricciQuadratic,
    (riemannianMetric p m).ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl)]
    using h.continuousAt

/-- Once proved for the actual tensor off the axis, the same quantitative
bound holds everywhere by continuity. -/
theorem ricci_lower_extension {p m : ℕ}
    (haway : ∀ q : Space p m, q.1 ≠ 0 → ∀ v : Space p m,
      axisMargin q * metricTensor q v v ≤ ricciQuadratic q v) :
    ∀ q v : Space p m, axisMargin q * metricTensor q v v ≤ ricciQuadratic q v :=
  continuousQuadratic_lower_extension ricciQuadratic ricciQuadratic_continuous haway

theorem ricci_positive_extension {p m : ℕ}
    (haway : ∀ q : Space p m, q.1 ≠ 0 → ∀ v : Space p m,
      axisMargin q * metricTensor q v v ≤ ricciQuadratic q v) :
    ∀ q v : Space p m, v ≠ 0 → 0 < ricciQuadratic q v :=
  continuousQuadratic_positive_of_nonaxis_lower ricciQuadratic
    ricciQuadratic_continuous haway

end
end RicciVerification.Cartesian
