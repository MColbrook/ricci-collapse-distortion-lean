module

public import RicciVerification.BlowdownRotations
public import RicciVerification.BlowdownSection

/-! A canonical actual source rotation sends each spatial coordinate to
the fixed positive axis. The reflection is Mathlib's genuine orthogonal
reflection in the complement of the difference of equal-norm vectors.
No rotational transitivity or distance invariance is assumed. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def axisEuclidean (p : ℕ) (r : ℝ) : Cartesian.AngularAmbient p := PiLp.single 2 (0 : Fin (p+1)) r

 theorem axisEuclidean_norm (p : ℕ) (r : ℝ) : ‖axisEuclidean p r‖=|r| := by
  simp [axisEuclidean,PiLp.norm_single,Real.norm_eq_abs]

 def radialOrthogonal (p : ℕ) (u : Cartesian.AngularAmbient p) :
    Cartesian.AngularAmbient p ≃ₗᵢ[ℝ] Cartesian.AngularAmbient p :=
    (ℝ ∙ (u-axisEuclidean p ‖u‖))ᗮ.reflection

 theorem radialOrthogonal_apply {p : ℕ} (u : Cartesian.AngularAmbient p) :
    radialOrthogonal p u u=axisEuclidean p ‖u‖ := by
  apply Submodule.reflection_sub
  rw [axisEuclidean_norm,abs_of_nonneg (norm_nonneg _)]

 theorem spatialEuclidean_norm {p m : ℕ} (q : Cartesian.Space p m) :
    ‖(Cartesian.spatialCoordinates p).symm q.1‖=Real.sqrt (Cartesian.radiusSquared q) := by
  have hn : ‖(Cartesian.spatialCoordinates p).symm q.1‖^2=Cartesian.radiusSquared q := by
    rw [←real_inner_self_eq_norm_sq,←spatialCoordinates_pairing]
    simp only [ContinuousLinearEquiv.apply_symm_apply,Cartesian.radiusSquared,pow_two]
  rw [←hn,Real.sqrt_sq (norm_nonneg _)]

 def pointRotation {p m : ℕ} (q : Cartesian.Space p m) : Cartesian.Space p m →L[ℝ] Cartesian.Space p m :=
    spatialRotation p m (radialOrthogonal p ((Cartesian.spatialCoordinates p).symm q.1))

 theorem pointRotation_at_point {p m : ℕ} (q : Cartesian.Space p m) :
    pointRotation q q=axisSection p m (radialMap q) := by
  rw [pointRotation,spatialRotation_apply,orthogonalCoordinates_apply,radialOrthogonal_apply,axisSection_apply]
  apply Prod.ext
  · change Cartesian.spatialCoordinates p (axisEuclidean p ‖(Cartesian.spatialCoordinates p).symm q.1‖)=
      Pi.single (0 : Fin (p+1)) (Real.sqrt (Cartesian.radiusSquared q))
    rw [spatialEuclidean_norm q]
    rfl
  · rfl

 theorem pointRotation_distance {p m : ℕ} (q x y : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (pointRotation q x) (pointRotation q y)=
        @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y :=
    spatialRotation_distance _ x y

 theorem pointRotation_surjective {p m : ℕ} (q : Cartesian.Space p m) : Function.Surjective (pointRotation q) := by
  intro x
  refine ⟨spatialRotation p m (radialOrthogonal p ((Cartesian.spatialCoordinates p).symm q.1)).symm x,?_⟩
  change spatialRotation p m (radialOrthogonal p ((Cartesian.spatialCoordinates p).symm q.1))
    (spatialRotation p m (radialOrthogonal p ((Cartesian.spatialCoordinates p).symm q.1)).symm x)=x
  have h := spatialRotation_symm_apply (radialOrthogonal p ((Cartesian.spatialCoordinates p).symm q.1)).symm x
  simpa only [LinearIsometryEquiv.symm_symm] using h

#print axioms radialOrthogonal_apply
#print axioms spatialEuclidean_norm
#print axioms pointRotation_at_point
#print axioms pointRotation_distance
#print axioms pointRotation_surjective
end
end RicciVerification.Blowdown
