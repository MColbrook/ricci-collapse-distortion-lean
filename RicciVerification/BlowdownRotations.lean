module

public import RicciVerification.PolarCharts
public import RicciVerification.CartesianMetricMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Genuine orthogonal symmetries of the paper's actual Cartesian metric.
The canonical Euclidean orthogonal map is conjugated into Cartesian
coordinates; its exact differential preserves the full tensor. Actual
ambient distance preservation follows in both directions. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def orthogonalCoordinates (p : ℕ) (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) :
    (Fin (p+1) → ℝ) →L[ℝ] (Fin (p+1) → ℝ) :=
    (Cartesian.spatialCoordinates p).toContinuousLinearMap.comp
      (A.toContinuousLinearEquiv.toContinuousLinearMap.comp (Cartesian.spatialCoordinates p).symm.toContinuousLinearMap)

 theorem orthogonalCoordinates_apply {p : ℕ} (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p)
    (u : Fin (p+1) → ℝ) :
    orthogonalCoordinates p A u=Cartesian.spatialCoordinates p (A ((Cartesian.spatialCoordinates p).symm u)) := rfl

 theorem spatialCoordinates_pairing {p : ℕ} (a b : Cartesian.AngularAmbient p) :
    (∑i,Cartesian.spatialCoordinates p a i*Cartesian.spatialCoordinates p b i)=inner ℝ a b := by
  simp [PiLp.inner_apply,Cartesian.spatialCoordinates,mul_comm]

 theorem orthogonalCoordinates_pairing {p : ℕ} (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p)
    (u v : Fin (p+1) → ℝ) :
    (∑i,orthogonalCoordinates p A u i*orthogonalCoordinates p A v i)=∑i,u i*v i := by
  change (∑i,Cartesian.spatialCoordinates p (A ((Cartesian.spatialCoordinates p).symm u)) i*
    Cartesian.spatialCoordinates p (A ((Cartesian.spatialCoordinates p).symm v)) i)=_
  rw [spatialCoordinates_pairing,A.inner_map_map]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (spatialCoordinates_pairing ((Cartesian.spatialCoordinates p).symm u) ((Cartesian.spatialCoordinates p).symm v)).symm

 theorem orthogonalCoordinates_symm_apply {p : ℕ}
    (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) (u : Fin (p+1) → ℝ) :
    orthogonalCoordinates p A.symm (orthogonalCoordinates p A u)=u := by
  simp only [orthogonalCoordinates_apply,ContinuousLinearEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]

 def spatialRotation (p m : ℕ) (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) :
    Cartesian.Space p m →L[ℝ] Cartesian.Space p m :=
    (orthogonalCoordinates p A).prodMap (ContinuousLinearMap.id ℝ (Cartesian.GroupCoordinates m))

 theorem spatialRotation_apply {p m : ℕ} (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p)
    (q : Cartesian.Space p m) : spatialRotation p m A q=(orthogonalCoordinates p A q.1,q.2) := rfl

 theorem spatialRotation_radiusSquared {p m : ℕ} (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p)
    (q : Cartesian.Space p m) : Cartesian.radiusSquared (spatialRotation p m A q)=Cartesian.radiusSquared q := by
  simpa only [Cartesian.radiusSquared,spatialRotation_apply,pow_two] using orthogonalCoordinates_pairing A q.1 q.1

 theorem spatialRotation_metricTensor {p m : ℕ}
    (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) (q v w : Cartesian.Space p m) :
    Cartesian.metricTensor (spatialRotation p m A q) (spatialRotation p m A v) (spatialRotation p m A w)=
      Cartesian.metricTensor q v w := by
  have hU : Cartesian.baseU (spatialRotation p m A q)=Cartesian.baseU q := by
    unfold Cartesian.baseU
    rw [spatialRotation_radiusSquared]
  have hL : Cartesian.baseL (spatialRotation p m A q)=Cartesian.baseL q := by
    unfold Cartesian.baseL
    rw [hU]
  have hS : Cartesian.sphericalWeight (spatialRotation p m A q)=Cartesian.sphericalWeight q := by
    unfold Cartesian.sphericalWeight
    rw [hU]
  have hK : Cartesian.axisCorrection (spatialRotation p m A q)=Cartesian.axisCorrection q := by
    unfold Cartesian.axisCorrection
    rw [hU]
  have hA : Cartesian.horizontalWeight (spatialRotation p m A q)=Cartesian.horizontalWeight q := by
    unfold Cartesian.horizontalWeight
    rw [hL]
  have hB : Cartesian.centralWeight (spatialRotation p m A q)=Cartesian.centralWeight q := by
    unfold Cartesian.centralWeight
    rw [hU,hL]
  rw [Cartesian.metricTensor_apply,Cartesian.metricTensor_apply,hS,hK,hA,hB]
  simp only [spatialRotation_apply,orthogonalCoordinates_pairing]

 theorem spatialRotation_symm_apply {p m : ℕ}
    (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) (q : Cartesian.Space p m) :
    spatialRotation p m A.symm (spatialRotation p m A q)=q := by
  simp only [spatialRotation_apply,orthogonalCoordinates_symm_apply]

 theorem spatialRotation_distance_le {p m : ℕ}
    (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) (x y : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (spatialRotation p m A x) (spatialRotation p m A y)≤
        @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  apply Geometry.cartesianMap_dist_le (spatialRotation p m A) (spatialRotation p m A).contDiff
  intro q v
  rw [(spatialRotation p m A).hasFDerivAt.fderiv]
  exact (spatialRotation_metricTensor A q v v).le

 theorem spatialRotation_distance {p m : ℕ}
    (A : Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p) (x y : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (spatialRotation p m A x) (spatialRotation p m A y)=
        @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  apply le_antisymm (spatialRotation_distance_le A x y)
  have h := spatialRotation_distance_le A.symm (spatialRotation p m A x) (spatialRotation p m A y)
  simpa only [spatialRotation_symm_apply] using h

#print axioms orthogonalCoordinates_pairing
#print axioms spatialRotation_radiusSquared
#print axioms spatialRotation_metricTensor
#print axioms spatialRotation_symm_apply
#print axioms spatialRotation_distance
end
end RicciVerification.Blowdown
