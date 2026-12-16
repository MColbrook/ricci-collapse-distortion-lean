module

public import RicciVerification.VariableBergerMetricDerivative
public import RicciVerification.BergerBaseLinear

/-! Continuous packaging and actual metric compatibility of the checked
pointwise varying-Berger connection-difference algebra. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

def continuousBilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (b : F →ₗ[ℝ] F →ₗ[ℝ] F) : F →L[ℝ] F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] F) ≃ₗ[ℝ] (F →L[ℝ] F)).toLinearMap.comp b)

def referenceBilinear {m : ℕ} (q : Space m) :
    TangentSpace (model m) q →ₗ[ℝ] TangentSpace (model m) q →ₗ[ℝ] ℝ :=
  (referenceForm q).toLinearMap₁₂

def connectionDifference {m : ℕ} (A B : ℝ → ℝ) (q : Space m) :
    TangentSpace (model m) q →L[ℝ] TangentSpace (model m) q →L[ℝ] TangentSpace (model m) q :=
  continuousBilinear (BergerBaseAlgebra.differenceMap (referenceBilinear q)
    (radialField q) (Xi q) (Phi q).toLinearMap (A q.1) (B q.1) (deriv A q.1) (deriv B q.1))

theorem connectionDifference_apply {m : ℕ} (A B : ℝ → ℝ) (q : Space m)
    (y u : TangentSpace (model m) q) :
    connectionDifference A B q y u = BergerBaseAlgebra.difference (referenceBilinear q)
      (radialField q) (Xi q) (Phi q).toLinearMap (A q.1) (B q.1) (deriv A q.1) (deriv B q.1) u y := rfl

theorem connectionDifference_symm {m : ℕ} (A B : ℝ → ℝ) (q : Space m)
    (y u : TangentSpace (model m) q) :
    connectionDifference A B q y u = connectionDifference A B q u y := by
  rw [connectionDifference_apply, connectionDifference_apply]
  exact BergerBaseAlgebra.difference_symm (referenceBilinear q) (referenceForm_symm q)
    (radialField q) (Xi q) (Phi q).toLinearMap _ _ _ _ u y

theorem riemannianMetric_inner_algebra {m : ℕ} (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    (q : Space m) (y z : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).inner q y z =
      BergerBaseAlgebra.metric (referenceBilinear q) (radialField q) (Xi q) (A q.1) (B q.1) y z := by
  rw [riemannianMetric_inner_reference]
  change _ = A q.1 * referenceForm q y z +
    (1 - A q.1) * referenceForm q (radialField q) y * referenceForm q (radialField q) z +
    (B q.1 - A q.1) * referenceForm q (Xi q) y * referenceForm q (Xi q) z
  rw [referenceForm_radial, referenceForm_radial, referenceForm_Xi, referenceForm_Xi]
  ring

theorem connectionDifference_compatibility {m : ℕ} (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    (q : Space m) (u y z : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).inner q (connectionDifference A B q y u) z +
      (riemannianMetric m A B hA hB hAp hBp).inner q y (connectionDifference A B q z u) =
      deriv A q.1 * u.1 * (referenceForm q y z - y.1 * z.1 - eta q y * eta q z) +
      deriv B q.1 * u.1 * (eta q y * eta q z) +
      (B q.1 - A q.1) * (referenceForm q (Phi q u) y * eta q z +
        eta q y * referenceForm q (Phi q u) z) := by
  rw [riemannianMetric_inner_algebra, riemannianMetric_inner_algebra,
    connectionDifference_apply, connectionDifference_apply]
  have h := BergerBaseAlgebra.difference_compatibility (referenceBilinear q) (referenceForm_symm q)
    (radialField q) (Xi q) (radial_unit q) (Xi_unit q) (radial_Xi_orthogonal q)
    (Phi q).toLinearMap (Phi_skew q) (Phi_radial q) (Phi_Xi q)
    (hAp q.1).ne' (hBp q.1).ne' (deriv A q.1) (deriv B q.1) u y z
  change _ = deriv A q.1 * referenceForm q (radialField q) u *
      (referenceForm q y z - referenceForm q (radialField q) y * referenceForm q (radialField q) z -
        referenceForm q (Xi q) y * referenceForm q (Xi q) z) +
      deriv B q.1 * referenceForm q (radialField q) u * referenceForm q (Xi q) y * referenceForm q (Xi q) z +
      (B q.1 - A q.1) * (referenceForm q (Phi q u) y * referenceForm q (Xi q) z +
        referenceForm q (Xi q) y * referenceForm q (Phi q u) z) at h
  rw [referenceForm_radial, referenceForm_radial, referenceForm_radial,
    referenceForm_Xi, referenceForm_Xi] at h
  simpa only [mul_assoc] using h

#print axioms connectionDifference_symm
#print axioms connectionDifference_compatibility

end
end RicciVerification.VariableBerger
