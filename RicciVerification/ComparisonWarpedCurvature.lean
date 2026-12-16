module

public import RicciVerification.ComparisonPolarMetric
public import RicciVerification.MetricScalarTransport
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Real
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Genuine curvature of the exact comparison profile on its open polar
chart, from canonical real-line and sphere curvature and actual warped-product
Ricci/sectional formulas. Global pole extension is separate. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.angularDimension

abbrev realLineMetric := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top

def radialMetric (S : ℝ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ
      (fun r : Compact.meridianInterval S => TangentSpace 𝓘(ℝ, ℝ) r) :=
  realLineMetric.restrictOpenTangentSpace (Compact.meridianInterval S)

theorem radialMetric_ricciTensor {S : ℝ} (r : Compact.meridianInterval S)
    (u v : TangentSpace 𝓘(ℝ, ℝ) r) : (radialMetric S).ricciTensor r u v = 0 := by
  letI : RiemannianBundle (fun x : Compact.meridianInterval S => TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(radialMetric S).toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle (radialMetric S)
  rw [ContMDiffRiemannianMetric.ricciTensor_def]
  have h := (leviCivitaConnection 𝓘(ℝ, ℝ) (Compact.meridianInterval S)).ricciTensor_eq_zero_of_finrank_le_one
    r (by simp)
  exact congrArg (fun T => T u v) h

theorem radialMetric_hessian {S : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (r : Compact.meridianInterval S) (u v : TangentSpace 𝓘(ℝ, ℝ) r) :
    Berger.metricHessian (radialMetric S) (fun r => f r) r u v =
      deriv (deriv f) r * (tangentSpaceCastModel 𝓘(ℝ, ℝ) r u) *
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) r v) := by
  letI : RiemannianBundle (fun x : Compact.meridianInterval S => TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(radialMetric S).toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle (radialMetric S)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ
      (fun r : Compact.meridianInterval S => TangentSpace 𝓘(ℝ, ℝ) r) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  change hessian 𝓘(ℝ, ℝ) (fun r : Compact.meridianInterval S => f r) r u v = _
  rw [hessian_eq_laplaceBeltrami_mul_inner_of_finrank_le_one (by simp),
    laplaceBeltrami_restrictOpenTangentSpace_real_eq_deriv_deriv
      (Compact.meridianInterval S) ((hf.contDiffAt (x := (r : ℝ))).of_le (by simp))]
  change deriv (deriv f) r * (radialMetric S).inner r u v = _
  rw [radialMetric, ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner, TauCeti.riemannianMetricVectorSpace_inner,
    Real.inner_apply]
  simp only [NormedSpace.fromTangentSpace, tangentSpaceOpenEquiv_apply,
    tangentSpaceCastModel, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
  dsimp
  ring

/-- Actual full Ricci tensor of ds²+H²g_(S^p), including all mixed entries. -/
theorem poleWarpMetric_ricciTensor {S : ℝ} {p : ℕ} (hS : 0 < S)
    (a : PolePolar S p) (u v : TangentSpace (polePolarModel p) a) :
    (poleWarpMetric p S hS).ricciTensor a u v =
      (-(p : ℝ) * deriv (deriv (profile S)) a.1 / profile S a.1) * u.1*v.1 +
      (((p : ℝ)-1) * (1-(deriv (profile S) a.1)^2) -
        profile S a.1 * deriv (deriv (profile S)) a.1) *
          Cartesian.roundBilinearForm a.2 u.2 v.2 := by
  letI : RiemannianBundle (fun r : Compact.meridianInterval S => TangentSpace 𝓘(ℝ, ℝ) r) :=
    ⟨(radialMetric S).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : PolePolar S p => TangentSpace (polePolarModel p) q) :=
    ⟨(poleWarpMetric p S hS).toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle (radialMetric S)
  letI := Bundle.instIsContMDiffRiemannianBundle (poleWarpMetric p S hS)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ
      (fun r : Compact.meridianInterval S => TangentSpace 𝓘(ℝ, ℝ) r) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (polePolarModel p) 1
      (ℝ × EuclideanSpace ℝ (Fin p))
      (fun q : PolePolar S p => TangentSpace (polePolarModel p) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hw : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 p) (Cartesian.RoundSphere p)
      (fun r : Compact.meridianInterval S => profile S r) :=
    ⟨fun a u v => ContMDiffRiemannianMetric.warpedProdTangentSpace_inner _ _ _ _ _ a u v⟩
  have hh := radialMetric_hessian (profile_contDiff S) a.1 u.1 v.1
  have hl := laplaceBeltrami_restrictOpenTangentSpace_real_eq_deriv_deriv
    (Compact.meridianInterval S) ((profile_contDiff S).contDiffAt.of_le (by simp))
    (x := a.1)
  have hg := sq_norm_mgradient_restrictOpenTangentSpace_real_eq_sq_deriv
    (Compact.meridianInterval S) ((profile_contDiff S).differentiable (by simp) a.1)
    (x := a.1)
  rw [(poleWarpMetric p S hS).ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl) a,
    hw.ricciTensor_eq ((profile_contDiff S).contMDiff.comp contMDiff_subtypeVal) a u v]
  simp only [tangentSpaceProdEquiv_apply]
  rw [← (radialMetric S).ricciTensor_def, radialMetric_ricciTensor]
  change hessian 𝓘(ℝ, ℝ) _ a.1 u.1 v.1 =
    deriv (deriv (profile S)) a.1 * u.1*v.1 at hh
  rw [hh, hl, hg, TauCeti.ricciTensor_sphere]
  rw [TauCeti.inner_tangentSpace_sphere]
  have hd : (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) : ℝ) = p := by simp
  rw [hd]
  change _ - _ + (((p : ℝ)-1) * Cartesian.roundBilinearForm a.2 u.2 v.2) - _ = _
  simp only [Cartesian.roundBilinearForm, Cartesian.sphereInclusionTangent,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  field_simp [(profile_pos hS a.1.property).ne']
  <;> ring

end
end RicciVerification.Comparison
