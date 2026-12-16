module

public import RicciVerification.VariableBergerConnection
public import RicciVerification.MetricScalarOperators
public import RicciVerification.BergerBaseCurvatureAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual gradient, Hessian and Laplace--Beltrami operator of an arbitrary
smooth radial function for the genuine varying Berger metric. All operators
are explicitly attached to the supplied metric, with no default metric used
in their definitions. Tau Ceti's gradient, Hessian and divergence definitions
and Mathlib's rank-one trace calculation are reused under Apache-2.0. -/

@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

variable {m : ℕ} (A B : ℝ → ℝ)
  (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
  (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)

theorem referenceBilinear_eval (q : Space m) (u v : TangentSpace (model m) q) :
    referenceBilinear q u v = referenceForm q u v := rfl

/-- The actual metric pairs its unit radial field with the radial covector. -/
theorem riemannianMetric_inner_radial (q : Space m) (v : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).inner q (radialField q) v = v.1 := by
  rw [riemannianMetric_inner]
  simp [radialField]

def shapeEnd (q : Space m) : TangentSpace (model m) q →ₗ[ℝ] TangentSpace (model m) q :=
  BergerBaseCurvature.S (radialField q) (Xi q)
    (deriv A q.1 / (2 * A q.1)) (deriv B q.1 / (2 * B q.1))

theorem shapeEnd_apply (q : Space m) (u : TangentSpace (model m) q) :
    shapeEnd A B q u =
      (deriv A q.1 / (2 * A q.1)) • (u - u.1 • radialField q - eta q u • Xi q) +
        (deriv B q.1 / (2 * B q.1) * eta q u) • Xi q := by
  simp only [shapeEnd, BergerBaseCurvature.S, BergerBaseCurvature.Q,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, BergerBaseCurvature.pair_apply,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi, smul_smul]

theorem connectionDifference_radial (q : Space m) (u : TangentSpace (model m) q) :
    connectionDifference A B q (radialField q) u = shapeEnd A B q u := by
  rw [connectionDifference_apply, shapeEnd_apply]
  simp only [BergerBaseAlgebra.difference, BergerBaseAlgebra.shape,
    BergerBaseAlgebra.horizontalVector, BergerBaseAlgebra.shapeForm,
    BergerBaseAlgebra.horizontal, referenceBilinear_eval,
    referenceForm_radial, Phi_radial, ContinuousLinearMap.coe_coe]
  have hv : referenceForm q (Xi q) (radialField q) = 0 := by
    rw [referenceForm_symm, referenceForm_radial]
    rfl
  have hu : referenceForm q u (radialField q) = u.1 := by
    rw [referenceForm_symm, referenceForm_radial]
  have hu' : referenceForm q u (1, 0) = u.1 := hu
  simp [hu', referenceForm_Xi, eta_apply, radialField]

theorem metricGradient_radial_function (ψ : ℝ → ℝ) (q : Space m) :
    Berger.metricGradient (riemannianMetric m A B hA hB hAp hBp)
      (fun q : Space m => ψ q.1) q = deriv ψ q.1 • radialField q := by
  apply Berger.metricGradient_eq
  intro u
  rw [map_smul, smul_apply, riemannianMetric_inner_radial,
    radial_comp_mvfderiv, smul_eq_mul]

theorem metricGradientNormSq_radial_function (ψ : ℝ → ℝ) (q : Space m) :
    Berger.metricGradientNormSq (riemannianMetric m A B hA hB hAp hBp)
      (fun q : Space m => ψ q.1) q = (deriv ψ q.1) ^ 2 := by
  rw [Berger.metricGradientNormSq_eq, metricGradient_radial_function]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [riemannianMetric_inner_radial]
  simp [radialField, pow_two]

/-- Actual covariant derivative of the radial gradient. -/
theorem leviCivitaConnection_radial_gradient (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (q : Space m) (u : TangentSpace (model m) q) :
    leviCivitaConnection m A B hA hB hAp hBp
      (fun q : Space m => deriv ψ q.1 • radialField q) q u =
      (deriv (deriv ψ) q.1 * u.1) • radialField q + deriv ψ q.1 • shapeEnd A B q u := by
  have hdψ : ContDiff ℝ ∞ (deriv ψ) := by simpa using hψ.deriv'
  have hs : ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun q : Space m => deriv ψ q.1) :=
    hdψ.contMDiff.comp contMDiff_fst
  have hr := (contMDiff_radial m).mdifferentiableAt (x := q) (by simp)
  have hs' := hs.mdifferentiableAt (x := q) (by simp)
  have hg := hs'.smul_section hr
  change leviCivitaConnection m A B hA hB hAp hBp
    ((fun q : Space m => deriv ψ q.1) • radialField) q u = _
  rw [leviCivitaConnection_apply A B hA hB hAp hBp hg u]
  change referenceConnection m ((fun q : Space m => deriv ψ q.1) • radialField) q u + _ = _
  rw [(referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hr hs' u,
    referenceConnection_radial, smul_zero, zero_add, radial_comp_mvfderiv]
  change (deriv (deriv ψ) q.1 * u.1) • radialField q +
    connectionDifference A B q (deriv ψ q.1 • radialField q) u = _
  rw [map_smul, smul_apply, connectionDifference_radial]

theorem shapeEnd_metric_pairing (q : Space m) (u v : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).inner q (shapeEnd A B q u) v =
      (deriv A q.1 / 2) *
        (referenceForm q u v - u.1 * v.1 - eta q u * eta q v) +
      (deriv B q.1 / 2) * (eta q u * eta q v) := by
  rw [shapeEnd_apply]
  simp only [map_add, map_sub, map_smul, add_apply,
    sub_apply, smul_apply, smul_eq_mul]
  rw [riemannianMetric_inner_reference, riemannianMetric_inner_radial,
    riemannianMetric_inner_reference]
  have hx : (Xi q).1 = 0 := rfl
  rw [hx, referenceForm_Xi]
  simp only [eta_apply, Xi, liftField, Hopf.eta_Xi]
  field_simp [(hAp q.1).ne', (hBp q.1).ne']
  <;> ring

/-- Full actual Hessian, including every mixed component. -/
theorem metricHessian_radial_function (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (q : Space m) (u v : TangentSpace (model m) q) :
    Berger.metricHessian (riemannianMetric m A B hA hB hAp hBp)
      (fun q : Space m => ψ q.1) q u v =
      deriv (deriv ψ) q.1 * u.1 * v.1 +
      deriv ψ q.1 * ((deriv A q.1 / 2) *
        (referenceForm q u v - u.1 * v.1 - eta q u * eta q v) +
        (deriv B q.1 / 2) * (eta q u * eta q v)) := by
  have hg : Berger.metricGradient (riemannianMetric m A B hA hB hAp hBp)
      (fun q : Space m => ψ q.1) = fun q => deriv ψ q.1 • radialField q :=
    funext (metricGradient_radial_function A B hA hB hAp hBp ψ)
  rw [Berger.metricHessian_eq_pair, hg]
  change (riemannianMetric m A B hA hB hAp hBp).inner q
    (leviCivitaConnection m A B hA hB hAp hBp _ q u) v = _
  rw [leviCivitaConnection_radial_gradient A B hA hB hAp hBp ψ hψ]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [riemannianMetric_inner_radial, shapeEnd_metric_pairing]


def radialHessianEnd (ψ : ℝ → ℝ) (q : Space m) :
    TangentSpace (model m) q →ₗ[ℝ] TangentSpace (model m) q :=
  deriv (deriv ψ) q.1 • (BergerBaseCurvature.pair (radialField q)).smulRight (radialField q) +
    deriv ψ q.1 • shapeEnd A B q

theorem radialHessianEnd_apply (ψ : ℝ → ℝ) (q : Space m)
    (u : TangentSpace (model m) q) :
    radialHessianEnd A B ψ q u =
      (deriv (deriv ψ) q.1 * u.1) • radialField q + deriv ψ q.1 • shapeEnd A B q u := by
  simp only [radialHessianEnd, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, BergerBaseCurvature.pair_apply,
    ← referenceForm_eq_inner, referenceForm_radial, smul_smul]

theorem trace_shapeEnd (q : Space m) :
    LinearMap.trace ℝ (TangentSpace (model m) q) (shapeEnd A B q) =
      2 * (m : ℝ) * (deriv A q.1 / (2 * A q.1)) + deriv B q.1 / (2 * B q.1) := by
  have h := BergerBaseCurvature.trace_S (radialField q) (Xi q)
    (by rw [← referenceForm_eq_inner, radial_unit])
    (by rw [← referenceForm_eq_inner, Xi_unit])
    (by rw [← referenceForm_eq_inner, radial_Xi_orthogonal])
    (deriv A q.1 / (2 * A q.1)) (deriv B q.1 / (2 * B q.1))
  have hdim : Module.finrank ℝ (TangentSpace (model m) q) = 2 * m + 2 := by
    simp [TangentSpace, model, Hopf.model]
    omega
  change LinearMap.trace ℝ (TangentSpace (model m) q) _ = _
  dsimp only [shapeEnd]
  rw [h, hdim]
  push_cast
  ring

theorem trace_radialHessianEnd (ψ : ℝ → ℝ) (q : Space m) :
    LinearMap.trace ℝ (TangentSpace (model m) q) (radialHessianEnd A B ψ q) =
      deriv (deriv ψ) q.1 + (2 * (m : ℝ) * (deriv A q.1 / (2 * A q.1)) +
        deriv B q.1 / (2 * B q.1)) * deriv ψ q.1 := by
  simp only [radialHessianEnd, map_add, map_smul, LinearMap.trace_smulRight,
    BergerBaseCurvature.pair_apply, ← referenceForm_eq_inner, radial_unit,
    trace_shapeEnd, smul_eq_mul]
  ring

/-- Actual Laplace--Beltrami operator, obtained by tracing the actual
covariant derivative of the radial gradient. -/
theorem metricLaplacian_radial_function (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (q : Space m) :
    Berger.metricLaplacian (riemannianMetric m A B hA hB hAp hBp)
      (fun q : Space m => ψ q.1) q =
      deriv (deriv ψ) q.1 + (2 * (m : ℝ) * (deriv A q.1 / (2 * A q.1)) +
        deriv B q.1 / (2 * B q.1)) * deriv ψ q.1 := by
  have hg : Berger.metricGradient (riemannianMetric m A B hA hB hAp hBp)
      (fun q : Space m => ψ q.1) = fun q => deriv ψ q.1 • radialField q :=
    funext (metricGradient_radial_function A B hA hB hAp hBp ψ)
  rw [Berger.metricLaplacian_eq_trace, hg]
  change LinearMap.trace ℝ (TangentSpace (model m) q)
    (leviCivitaConnection m A B hA hB hAp hBp
      (fun q : Space m => deriv ψ q.1 • radialField q) q).toLinearMap = _
  have hEnd : (leviCivitaConnection m A B hA hB hAp hBp
      (fun q : Space m => deriv ψ q.1 • radialField q) q).toLinearMap =
        radialHessianEnd A B ψ q := by
    ext u
    rw [ContinuousLinearMap.coe_coe, radialHessianEnd_apply,
      leviCivitaConnection_radial_gradient A B hA hB hAp hBp ψ hψ]
  rw [hEnd, trace_radialHessianEnd]

end
end RicciVerification.VariableBerger
