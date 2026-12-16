module

public import RicciVerification.PointedDifferential
public import RicciVerification.CompactDistance
import Mathlib.Tactic.Linarith

/-! Actual Riemannian norm consequences of the pointed pullback tensor
comparison. Both tangent norms are explicitly installed from the genuine
constructed metrics, rather than from Cartesian coordinate product norms. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem sphereMap_native_norm_bounds {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hC : 0 ≤ c) (q : Cartesian.Space p m)
    (hbound : ∀ v : Cartesian.Space p m,
      pullbackTensor S q v v ≤ c^2*Cartesian.metricTensor q v v ∧
      Cartesian.metricTensor q v v ≤ c^2*pullbackTensor S q v v) :
    letI := Cartesian.cartesianRiemannianBundle p m
    letI := Compact.metricRiemannianBundle p m S hS
    ∀ u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q,
      ‖mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q u‖ ≤ c*‖u‖ ∧
      ‖u‖ ≤ c*‖mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q u‖ := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Compact.metricRiemannianBundle p m S hS
  intro u
  let L := mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q
  let v := NormedSpace.fromTangentSpace q u
  have hsource : Cartesian.metricTensor q v v = ‖u‖^2 := by
    change (Cartesian.riemannianMetric p m).inner q u u = ‖u‖^2
    exact real_inner_self_eq_norm_sq u
  have htarget : pullbackTensor S q v v = ‖L u‖^2 := by
    rw [pullbackTensor_eq_native_inner hS]
    simp only [v,ContinuousLinearEquiv.symm_apply_apply]
    change (Compact.riemannianMetric p m S hS).inner (sphereMap p m S hS q) (L u) (L u) = ‖L u‖^2
    exact real_inner_self_eq_norm_sq (L u)
  have hb := hbound v
  rw [hsource,htarget] at hb
  constructor
  · apply (sq_le_sq₀ (norm_nonneg (L u)) (mul_nonneg hC (norm_nonneg u))).mp
    simpa only [mul_pow] using hb.1
  · apply (sq_le_sq₀ (norm_nonneg u) (mul_nonneg hC (norm_nonneg (L u)))).mp
    simpa only [mul_pow] using hb.2

#print axioms sphereMap_native_norm_bounds

end
end RicciVerification.Pointed
