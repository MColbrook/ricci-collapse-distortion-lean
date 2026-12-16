module

public import RicciVerification.CompactPoleDensity
public import RicciVerification.MetricRicciRegularity
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.TangentBundle
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-! Actual Ricci continuity and extension across both collapsed poles.

The global test fields are genuine native sphere tangent projections of
constant ambient vectors. They span each tangent space, so continuity
extends a tensor inequality established away from the poles to every
native tangent vector. The offpole inequality remains an explicit proof
input; this module does not postulate or define a surrogate Ricci tensor.

Reuses the genuine tangent-projection smoothness, product vector fields,
and Ricci/Levi-Civita regularity APIs from TauCeti commit
c7c4564a2d2b8569c6b0b754ab2de02515355909, The Tau Ceti contributors,
Apache-2.0; license text: LICENSES/Apache-2.0.txt. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

abbrev TangentModel (p m : ℕ) :=
  EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1))

/-- A globally smooth native tangent field, obtained by projecting a fixed
ambient vector onto each of the two sphere tangent spaces. -/
def projectedTangentField {p m : ℕ} (v : Ambient p m)
    (q : Manifold p m) : TangentSpace (model p m) q :=
  prodVectorField
    (fun x : PoleSphere p => TauCeti.sphereTangentProj (n := p + 1) x v.1)
    (fun z : HopfSphere m => TauCeti.sphereTangentProj (n := 2 * m + 1) z v.2) q

theorem projectedTangentField_contMDiff {p m : ℕ} (v : Ambient p m) :
    ContMDiff (model p m) (model p m).tangent ∞
      (fun q : Manifold p m =>
        (⟨q, projectedTangentField v q⟩ : TangentBundle (model p m) (Manifold p m))) := by
  exact contMDiff_prodVectorField
    (TauCeti.contMDiff_sphereTangentProj contMDiff_id contMDiff_const)
    (TauCeti.contMDiff_sphereTangentProj contMDiff_id contMDiff_const)

/-- These global fields span each actual tangent fibre. -/
theorem projectedTangentField_spans {p m : ℕ} (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    projectedTangentField (mvfderiv (model p m) inclusion q u) q = u := by
  rw [inclusion_mvfderiv]
  apply Prod.ext
  · simpa only [projectedTangentField, prodVectorField_fst, mvfderiv_apply_eq_mfderiv_apply]
      using TauCeti.sphereTangentProj_mfderiv_subtypeVal q.1 u.1
  · simpa only [projectedTangentField, prodVectorField_snd, mvfderiv_apply_eq_mfderiv_apply]
      using TauCeti.sphereTangentProj_mfderiv_subtypeVal q.2 u.2

variable {p m : ℕ}
  (g : ContMDiffRiemannianMetric (model p m) ∞ (TangentModel p m)
    (fun q : Manifold p m => TangentSpace (model p m) q))

theorem projected_metric_continuous (v : Ambient p m) :
    Continuous (fun q : Manifold p m =>
      g.inner q (projectedTangentField v q) (projectedTangentField v q)) := by
  exact (g.contMDiff_inner (projectedTangentField_contMDiff v)
    (projectedTangentField_contMDiff v)).continuous

/-- Continuity of the actual canonical Ricci trace of the Levi-Civita
connection of `g`, evaluated on each globally spanning test field. -/
theorem projected_ricci_continuous (v : Ambient p m) :
    Continuous (fun q : Manifold p m =>
      g.ricciTensor q (projectedTangentField v q) (projectedTangentField v q)) := by
  exact Geometry.metric_ricci_pairing_continuous g
    (projectedTangentField_contMDiff v) (projectedTangentField_contMDiff v)

/-- A quantitative lower bound proved for the actual tensor away from
both poles holds on all tangent fibres, including both collapsing poles. -/
theorem ricci_lower_extension (lowerBound : ℝ)
    (haway : ∀ q : Manifold p m, AwayFromPoles q →
      ∀ u : TangentSpace (model p m) q,
        lowerBound * g.inner q u u ≤ g.ricciTensor q u u) :
    ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      lowerBound * g.inner q u u ≤ g.ricciTensor q u u := by
  intro q u
  let v : Ambient p m := mvfderiv (model p m) inclusion q u
  have hclosed : IsClosed {x : Manifold p m |
      lowerBound * g.inner x (projectedTangentField v x) (projectedTangentField v x) ≤
        g.ricciTensor x (projectedTangentField v x) (projectedTangentField v x)} :=
    isClosed_le (continuous_const.mul (projected_metric_continuous g v))
      (projected_ricci_continuous g v)
  have hsubset : {x : Manifold p m | AwayFromPoles x} ⊆
      {x : Manifold p m |
        lowerBound * g.inner x (projectedTangentField v x) (projectedTangentField v x) ≤
          g.ricciTensor x (projectedTangentField v x) (projectedTangentField v x)} :=
    fun x hx => haway x hx (projectedTangentField v x)
  have hevery := (closure_minimal hsubset hclosed) (awayFromPoles_dense p m q)
  have hu : projectedTangentField v q = u := projectedTangentField_spans q u
  simpa only [Set.mem_setOf_eq, hu] using hevery

#print axioms projectedTangentField_contMDiff
#print axioms projectedTangentField_spans
#print axioms projected_ricci_continuous
#print axioms ricci_lower_extension

end
end RicciVerification.Compact