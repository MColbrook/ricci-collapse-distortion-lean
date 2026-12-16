module

public import RicciVerification.BlowdownBoundaryCoordinates
public import RicciVerification.BlowdownFibreCollapse
public import RicciVerification.BlowdownBallConfinement
public import RicciVerification.MetricRescale

/-! Actual full-manifold blowdown maps, fixed-angle lifts and quotient
error. The ordinary source metric is exactly d_g/R; the target is the
literal completed L2 Grushin product. Spherical error is measured using
true ambient distances and includes the source axis. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 @[instance_reducible] def fullRescaledMetricSpace (p m : ℕ) {R : ℝ} (hR : 0<R) :
    MetricSpace (Cartesian.Space p m) := Geometry.dividedMetric (Cartesian.cartesianMetricSpace p m) R hR

 theorem fullRescaledMetricSpace_dist {p m : ℕ} {R : ℝ} (hR : 0<R) (x y : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y=
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y/R := rfl

 def fullCoordinates {p m : ℕ} (R : ℝ) (q : Cartesian.Space p m) : Reduced.Space m :=
    inverseRescaling m R (radialMap q)

 def fullToLimit {p m : ℕ} (R : ℝ) (q : Cartesian.Space p m) : LimitSpace m := baseToLimit (fullCoordinates R q)

 def fullAxisSection (p : ℕ) {m : ℕ} (R : ℝ) (a : Reduced.Space m) : Cartesian.Space p m :=
    axisSection p m (rescaling m R a)

 theorem radialMap_zero (p m : ℕ) : radialMap (0 : Cartesian.Space p m)=0 := by
  ext i <;> simp [radialMap,Cartesian.radiusSquared]

 theorem fullCoordinates_zero (p m : ℕ) (R : ℝ) : fullCoordinates R (0 : Cartesian.Space p m)=0 := by
  rw [fullCoordinates,radialMap_zero,map_zero]

 theorem fullToLimit_zero (p m : ℕ) (R : ℝ) : fullToLimit R (0 : Cartesian.Space p m)=limitBasepoint m := by
  rw [fullToLimit,fullCoordinates_zero,baseToLimit_zero]

 theorem fullCoordinates_radial_nonneg {p m : ℕ} {R : ℝ} (hR : 0<R) (q : Cartesian.Space p m) :
    0≤Reduced.radial (fullCoordinates R q) :=
    mul_nonneg (inv_nonneg.mpr hR.le) (Real.sqrt_nonneg _)

 theorem fullCoordinates_section {p m : ℕ} {R : ℝ} (hR : 0<R) (a : Reduced.Space m)
    (ha : 0≤Reduced.radial a) : fullCoordinates R (fullAxisSection p R a)=a := by
  rw [fullCoordinates,fullAxisSection,radialMap_axisSection _
    (by rw [rescaling_radial];exact mul_nonneg hR.le ha),inverseRescaling_left hR.ne']

 theorem fullToLimit_section {p m : ℕ} {R : ℝ} (hR : 0<R) (a : Reduced.Space m)
    (ha : 0≤Reduced.radial a) : fullToLimit R (fullAxisSection p R a)=baseToLimit a := by
  rw [fullToLimit,fullCoordinates_section hR a ha]

 theorem fullCoordinates_dist_eq {p m : ℕ} {R : ℝ} (hR : 0<R) (x y : Cartesian.Space p m) :
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (fullCoordinates R x) (fullCoordinates R y)=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist (radialMap x) (radialMap y)/R := by
  rw [rescaledMetricSpace_dist hR,fullCoordinates,fullCoordinates,
    inverseRescaling_right hR.ne',inverseRescaling_right hR.ne']

 theorem fullCoordinates_dist_le {p m : ℕ} {R : ℝ} (hR : 0<R) (x y : Cartesian.Space p m) :
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (fullCoordinates R x) (fullCoordinates R y)≤
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y := by
  rw [fullCoordinates_dist_eq hR,fullRescaledMetricSpace_dist hR]
  exact div_le_div_of_nonneg_right (radialMap_dist_le x y) hR.le

 theorem fullAxisSection_dist {p m : ℕ} {R : ℝ} (hR : 0<R) (a b : Reduced.Space m)
    (ha : 0≤Reduced.radial a) (hb : 0≤Reduced.radial b) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (fullAxisSection p R a) (fullAxisSection p R b)=
        @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a b := by
  rw [fullRescaledMetricSpace_dist hR,fullAxisSection,fullAxisSection,
    axisSection_dist _ _ (by rw [rescaling_radial];exact mul_nonneg hR.le ha)
      (by rw [rescaling_radial];exact mul_nonneg hR.le hb),rescaledMetricSpace_dist hR]

 theorem fullRadius_le_of_ball {p m : ℕ} {R T : ℝ} (hR : 0<R) (q : Cartesian.Space p m)
    (hq : @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 q<T) :
    Real.sqrt (Cartesian.radiusSquared q)≤R*T := by
  rw [fullRescaledMetricSpace_dist hR] at hq
  have hfull : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 q<R*T := by
    have h := (div_lt_iff₀ hR).mp hq
    nlinarith only [h]
  have hp := radialMap_dist_le (0 : Cartesian.Space p m) q
  rw [radialMap_zero] at hp
  have hr := radial_abs_le_of_dist_lt (hp.trans_lt hfull)
  simpa only [Reduced.radial,radialMap,abs_of_nonneg (Real.sqrt_nonneg _)] using hr

 theorem fullCoordinates_pair_error {p m : ℕ} (hp : p≠0) {R T : ℝ} (hR : 0<R)
    (x y : Cartesian.Space p m)
    (hx : @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 x<T)
    (hy : @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 y<T) :
    |@dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist (fullCoordinates R x) (fullCoordinates R y)-
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y|≤2*sphericalError T R := by
  have hfx := fibre_section_rescaled_bound hp hR x (fullRadius_le_of_ball hR x hx)
  have hfy := fibre_section_rescaled_bound hp hR y (fullRadius_le_of_ball hR y hy)
  rw [completedSection_projection] at hfx hfy
  have h := @dist_dist_dist_le (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
    x y (axisSection p m (radialMap x)) (axisSection p m (radialMap y))
  rw [Real.dist_eq,axisSection_dist (p := p) (radialMap x) (radialMap y)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
  have hdiv := div_le_div_of_nonneg_right h hR.le
  have habs (d : ℝ) : |d/R|=|d|/R := by rw [abs_div,abs_of_pos hR]
  rw [add_div,←habs,sub_div] at hdiv
  rw [fullCoordinates_dist_eq hR,fullRescaledMetricSpace_dist hR,abs_sub_comm]
  linarith only [hdiv,hfx,hfy]

#print axioms fullCoordinates_zero
#print axioms fullToLimit_zero
#print axioms fullCoordinates_radial_nonneg
#print axioms fullCoordinates_section
#print axioms fullCoordinates_dist_le
#print axioms fullAxisSection_dist
#print axioms fullRadius_le_of_ball
#print axioms fullCoordinates_pair_error
end
end RicciVerification.Blowdown
