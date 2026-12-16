module

public import RicciVerification.RadialMotion
public import RicciVerification.BlowdownFibreCollapse
public import RicciVerification.BlowdownRotationNormalization
public import RicciVerification.SphereChordBound
public import RicciVerification.RadialSpatialBallBounds

/-! Actual spatial motion through a radial segment followed by a round
angular segment. Orthogonal source isometries reduce the radial segment
to the proved fixed-axis section. Chord control is used only to estimate
the genuine canonical round angular length. -/
@[expose] public section
open InnerProductGeometry
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 theorem rotatedAngular_axis {p m : ℕ} (h : Cartesian.GroupCoordinates m)
    (r : Cartesian.positiveRadii) (θ : Cartesian.RoundSphere p) :
    spatialRotation p m (radialOrthogonal p (θ : Cartesian.AngularAmbient p))
      (angularMap (r,h) θ)=axisSection p m (radialRay h (r : ℝ)) := by
  rw [spatialRotation_apply,orthogonalCoordinates_apply,angularMap_apply]
  simp only [map_smul,ContinuousLinearEquiv.symm_apply_apply,radialOrthogonal_apply,
    Cartesian.unitSphere_norm]
  rw [axisSection_apply]
  dsimp only [radialRay,Reduced.radial]
  apply Prod.ext
  · change (r : ℝ) • Cartesian.spatialCoordinates p (axisEuclidean p 1)=
      Pi.single (0 : Fin (p+1)) (r : ℝ)
    funext i
    by_cases hi : i=0
    · subst i
      simp [axisEuclidean,Cartesian.spatialCoordinates]
    · simp [axisEuclidean,Cartesian.spatialCoordinates,hi]
  · rfl

 theorem angularMap_radial_distance_le {p m : ℕ} (h : Cartesian.GroupCoordinates m)
    (r s : Cartesian.positiveRadii) (θ : Cartesian.RoundSphere p) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (angularMap (r,h) θ) (angularMap (s,h) θ)≤|(r : ℝ)-(s : ℝ)| := by
  have hd := spatialRotation_distance (radialOrthogonal p (θ : Cartesian.AngularAmbient p))
    (angularMap (r,h) θ) (angularMap (s,h) θ)
  rw [rotatedAngular_axis,rotatedAngular_axis] at hd
  rw [←hd]
  exact (axisSection_dist_le (radialRay h (r : ℝ)) (radialRay h (s : ℝ))).trans
    (radialRay_dist_le h (r : ℝ) (s : ℝ))

 theorem angularMap_distance_le_polar {p m : ℕ} (hp : p≠0)
    (h : Cartesian.GroupCoordinates m) (r s : Cartesian.positiveRadii)
    (θ φ : Cartesian.RoundSphere p) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (angularMap (r,h) θ) (angularMap (s,h) φ)≤
      |(r : ℝ)-(s : ℝ)|+(Real.pi/2)*Cartesian.polarSpatialWeight (s : ℝ)*
        (‖(r : ℝ) • (θ : Cartesian.AngularAmbient p)-(s : ℝ) • (φ : Cartesian.AngularAmbient p)‖+
          |(r : ℝ)-(s : ℝ)|) := by
  have hn : (s : ℝ)*‖(θ : Cartesian.AngularAmbient p)-(φ : Cartesian.AngularAmbient p)‖≤
      ‖(r : ℝ) • (θ : Cartesian.AngularAmbient p)-(s : ℝ) • (φ : Cartesian.AngularAmbient p)‖+
        |(r : ℝ)-(s : ℝ)| := by
    calc
      _ = ‖(s : ℝ) • ((θ : Cartesian.AngularAmbient p)-(φ : Cartesian.AngularAmbient p))‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.property]
      _ = ‖((s : ℝ)-(r : ℝ)) • (θ : Cartesian.AngularAmbient p)+
          ((r : ℝ) • (θ : Cartesian.AngularAmbient p)-(s : ℝ) • (φ : Cartesian.AngularAmbient p))‖ := by
        congr 1
        rw [smul_sub,sub_smul]
        abel
      _ ≤ _ := by
        have hh := norm_add_le (((s : ℝ)-(r : ℝ)) • (θ : Cartesian.AngularAmbient p))
          ((r : ℝ) • (θ : Cartesian.AngularAmbient p)-(s : ℝ) • (φ : Cartesian.AngularAmbient p))
        simpa only [norm_smul,Real.norm_eq_abs,Cartesian.unitSphere_norm,mul_one,abs_sub_comm,add_comm] using hh
  have ha := Geometry.angle_le_pi_half_chord (θ : Cartesian.AngularAmbient p)
    (φ : Cartesian.AngularAmbient p) (Cartesian.unitSphere_norm θ) (Cartesian.unitSphere_norm φ)
  have hF : paperF (s : ℝ)=(s : ℝ)*Cartesian.polarSpatialWeight (s : ℝ) := rfl
  have hang := (angularMap_distance_le_angle hp (s,h) θ φ).trans
    (mul_le_mul_of_nonneg_left ha (paperF_pos s.property).le)
  rw [hF] at hang
  have hnorm := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (by positivity : 0≤Real.pi/2) (Cartesian.polarSpatialWeight_pos (s : ℝ)).le)
  have hangle : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (angularMap (s,h) θ) (angularMap (s,h) φ)≤
      (Real.pi/2)*Cartesian.polarSpatialWeight (s : ℝ)*
        (‖(r : ℝ) • (θ : Cartesian.AngularAmbient p)-(s : ℝ) • (φ : Cartesian.AngularAmbient p)‖+
          |(r : ℝ)-(s : ℝ)|) := by nlinarith only [hang,hnorm]
  exact (@dist_triangle (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
    (angularMap (r,h) θ) (angularMap (s,h) θ) (angularMap (s,h) φ)).trans
      (add_le_add (angularMap_radial_distance_le h r s θ) hangle)

 theorem spatialEuclidean_norm_le_sum_abs {p : ℕ} (u : Fin (p+1) → ℝ) :
    ‖(Cartesian.spatialCoordinates p).symm u‖≤∑i,|u i| := by
  have he : ‖(Cartesian.spatialCoordinates p).symm u‖^2=∑i,u i^2 := by
    rw [←real_inner_self_eq_norm_sq,←spatialCoordinates_pairing]
    simp only [ContinuousLinearEquiv.apply_symm_apply,pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg (u i))).mp
  rw [he]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : Fin (p+1) => |u i|) (fun i _ => abs_nonneg _)

 theorem spatial_distance_le_polar {p m : ℕ} (hp : p≠0)
    (u v : Fin (p+1) → ℝ) (h : Cartesian.GroupCoordinates m)
    (hu : 0<Real.sqrt (Cartesian.radiusSquared (u,h)))
    (hv : 0<Real.sqrt (Cartesian.radiusSquared (v,h))) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist (u,h) (v,h)≤
      |Real.sqrt (Cartesian.radiusSquared (u,h))-Real.sqrt (Cartesian.radiusSquared (v,h))|+
      (Real.pi/2)*Cartesian.polarSpatialWeight (Real.sqrt (Cartesian.radiusSquared (v,h)))*
        (‖(Cartesian.spatialCoordinates p).symm u-(Cartesian.spatialCoordinates p).symm v‖+
          |Real.sqrt (Cartesian.radiusSquared (u,h))-Real.sqrt (Cartesian.radiusSquared (v,h))|) := by
  have hu0 : u≠0 := by
    intro hz
    simp only [Cartesian.radiusSquared,hz,Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),
      Finset.sum_const_zero,Real.sqrt_zero,lt_self_iff_false] at hu
  have hv0 : v≠0 := by
    intro hz
    simp only [Cartesian.radiusSquared,hz,Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),
      Finset.sum_const_zero,Real.sqrt_zero,lt_self_iff_false] at hv
  obtain ⟨a,ha⟩ := Cartesian.warpedPolarAmbientMap_covers_nonaxis
    (⟨(u,h),hu0⟩ : Cartesian.nonaxis p m)
  obtain ⟨b,hb⟩ := Cartesian.warpedPolarAmbientMap_covers_nonaxis
    (⟨(v,h),hv0⟩ : Cartesian.nonaxis p m)
  change angularMap a.1 a.2=(u,h) at ha
  change angularMap b.1 b.2=(v,h) at hb
  have hga : a.1.2=h := congrArg Prod.snd ha
  have hgb : b.1.2=h := congrArg Prod.snd hb
  have ha' : angularMap (a.1.1,h) a.2=(u,h) := by
    have he : a.1=(a.1.1,h) := Prod.ext rfl hga
    rw [←he]
    exact ha
  have hb' : angularMap (b.1.1,h) b.2=(v,h) := by
    have he : b.1=(b.1.1,h) := Prod.ext rfl hgb
    rw [←he]
    exact hb
  have hra : Real.sqrt (Cartesian.radiusSquared (u,h))=(a.1.1 : ℝ) := by
    rw [←ha,angularMap_radiusSquared,Real.sqrt_sq a.1.1.property.le]
  have hrb : Real.sqrt (Cartesian.radiusSquared (v,h))=(b.1.1 : ℝ) := by
    rw [←hb,angularMap_radiusSquared,Real.sqrt_sq b.1.1.property.le]
  have hua := congrArg (fun q : Cartesian.Space p m => (Cartesian.spatialCoordinates p).symm q.1) ha
  have hvb := congrArg (fun q : Cartesian.Space p m => (Cartesian.spatialCoordinates p).symm q.1) hb
  change (Cartesian.spatialCoordinates p).symm ((a.1.1 : ℝ) •
    Cartesian.spatialCoordinates p (a.2 : Cartesian.AngularAmbient p))=(Cartesian.spatialCoordinates p).symm u at hua
  change (Cartesian.spatialCoordinates p).symm ((b.1.1 : ℝ) •
    Cartesian.spatialCoordinates p (b.2 : Cartesian.AngularAmbient p))=(Cartesian.spatialCoordinates p).symm v at hvb
  rw [map_smul,ContinuousLinearEquiv.symm_apply_apply] at hua hvb
  have hd := angularMap_distance_le_polar hp h a.1.1 b.1.1 a.2 b.2
  rw [ha',hb',hua,hvb,←hra,←hrb] at hd
  exact hd

#print axioms rotatedAngular_axis
#print axioms angularMap_radial_distance_le
#print axioms angularMap_distance_le_polar
#print axioms spatialEuclidean_norm_le_sum_abs
#print axioms spatial_distance_le_polar
end
end RicciVerification.Blowdown
