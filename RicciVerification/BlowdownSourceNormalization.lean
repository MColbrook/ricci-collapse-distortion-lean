module

public import RicciVerification.BlowdownRotationNormalization
public import RicciVerification.SourceTranslationNormalization
public import RicciVerification.BlowdownFullMaps

/-! Genuine normalization of every source basepoint by proved ambient
isometries. The original Heisenberg left translation and canonical
orthogonal reflection preserve the full actual metric. The normalized
point is exactly on the fixed positive radial axis, with group identity. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def canonicalRadialPoint (p m : ℕ) (r : ℝ) : Cartesian.Space p m :=
    axisSection p m (radialRay (0 : Cartesian.GroupCoordinates m) r)

 def sourceNormalize {p m : ℕ} (q x : Cartesian.Space p m) : Cartesian.Space p m :=
    pointRotation q (Cartesian.Orbit.leftTranslation (heisenbergInv (Cartesian.Orbit.groupPart q)) x)

 theorem sourceNormalize_at_point {p m : ℕ} (q : Cartesian.Space p m) :
    sourceNormalize q q=canonicalRadialPoint p m (Real.sqrt (Cartesian.radiusSquared q)) := by
  rw [sourceNormalize,Cartesian.Orbit.leftTranslation_inverse_groupPart]
  have hf := congrArg Prod.fst (pointRotation_at_point q)
  apply Prod.ext
  · exact hf
  · rfl

 theorem sourceNormalize_distance {p m : ℕ} (q x y : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (sourceNormalize q x) (sourceNormalize q y)=
        @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  rw [sourceNormalize,sourceNormalize,pointRotation_distance,Cartesian.Orbit.leftTranslation_distance]

 theorem sourceNormalize_divided_distance {p m : ℕ} {R : ℝ} (hR : 0<R) (q x y : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (sourceNormalize q x) (sourceNormalize q y)=
        @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y := by
  rw [fullRescaledMetricSpace_dist hR,fullRescaledMetricSpace_dist hR,sourceNormalize_distance]

 theorem sourceNormalize_surjective {p m : ℕ} (q : Cartesian.Space p m) :
    Function.Surjective (sourceNormalize q) := by
  intro x
  obtain ⟨y,hy⟩ := pointRotation_surjective q x
  obtain ⟨z,hz⟩ := (Cartesian.Orbit.leftTranslationEquiv p (heisenbergInv (Cartesian.Orbit.groupPart q))).surjective y
  change Cartesian.Orbit.leftTranslation (heisenbergInv (Cartesian.Orbit.groupPart q)) z=y at hz
  exact ⟨z,by rw [sourceNormalize,hz,hy]⟩

 theorem canonicalRadialPoint_origin_distance_le {p m : ℕ} {r : ℝ} (hr : 0≤r) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      0 (canonicalRadialPoint p m r)≤r := by
  have h := radialRay_dist_le (0 : Cartesian.GroupCoordinates m) (0 : ℝ) r
  change @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
    0 (radialRay (0 : Cartesian.GroupCoordinates m) r)≤|0-r| at h
  have hs := axisSection_dist (p := p) (0 : Reduced.Space m)
    (radialRay (0 : Cartesian.GroupCoordinates m) r) (by simp [Reduced.radial]) hr
  rw [(axisSection p m).map_zero] at hs
  rw [canonicalRadialPoint,hs]
  simpa only [zero_sub,abs_neg,abs_of_nonneg hr] using h

 theorem canonicalRadialPoint_scaled_origin_distance_le {p m : ℕ} {R r : ℝ} (hR : 0<R) (hr : 0≤r) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      0 (canonicalRadialPoint p m r)≤r/R := by
  rw [fullRescaledMetricSpace_dist hR]
  exact div_le_div_of_nonneg_right (canonicalRadialPoint_origin_distance_le hr) hR.le

 theorem canonicalRadialPoint_coordinates {p m : ℕ} {R r : ℝ} (hR : 0<R) (hr : 0≤r) :
    fullCoordinates R (canonicalRadialPoint p m r)=radialRay (0 : Cartesian.GroupCoordinates m) (r/R) := by
  rw [fullCoordinates,canonicalRadialPoint,radialMap_axisSection (p := p)
    (radialRay (0 : Cartesian.GroupCoordinates m) r) hr]
  ext i <;> simp [inverseRescaling_apply,radialRay,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

 theorem canonicalRadialPoint_target {p m : ℕ} {R r : ℝ} (hR : 0<R) (hr : 0≤r) :
    fullToLimit R (canonicalRadialPoint p m r)=pointAtHeight m (r/R) := by
  rw [fullToLimit,canonicalRadialPoint_coordinates hR hr]
  simp [baseToLimit,pointAtHeight,zeroCentral,completedCentral,radialRay,Reduced.radial]

 theorem sourceNormalize_target_at_point {p m : ℕ} {R : ℝ} (hR : 0<R) (q : Cartesian.Space p m) :
    fullToLimit R (sourceNormalize q q)=
      pointAtHeight m (Real.sqrt (Cartesian.radiusSquared q)/R) := by
  rw [sourceNormalize_at_point,canonicalRadialPoint_target hR (Real.sqrt_nonneg _)]

#print axioms sourceNormalize_at_point
#print axioms sourceNormalize_distance
#print axioms sourceNormalize_divided_distance
#print axioms sourceNormalize_surjective
#print axioms canonicalRadialPoint_origin_distance_le
#print axioms canonicalRadialPoint_coordinates
#print axioms canonicalRadialPoint_target
#print axioms sourceNormalize_target_at_point
end
end RicciVerification.Blowdown
