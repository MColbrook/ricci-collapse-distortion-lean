module

public import RicciVerification.MovingBlowdownMetric
public import RicciVerification.FlatBlowdownMetric
public import RicciVerification.BlowdownFullMaps

/-! Full-manifold maps for escaping radial centers. The actual spherical
projection and fixed-angle section are read in the genuine moving affine
coordinates. Their distance identities use full ambient source distances,
and the collapsed source axis is retained. -/
@[expose] public section
open Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 def movingFullCoordinates {p m : ℕ} (r R : ℝ) (q : Cartesian.Space p m) : Reduced.Space m :=
    movingInverseChart m r R (radialMap q)

 def movingFullToFlat {p m : ℕ} (r R : ℝ) (q : Cartesian.Space p m) : FlatSpace m :=
    flatCoordinates m (movingFullCoordinates r R q)

 def movingFullSection (p : ℕ) {m : ℕ} (r R : ℝ) (a : Reduced.Space m) : Cartesian.Space p m :=
    axisSection p m (movingChart m r R a)

 def movingFullBasepoint (p m : ℕ) (r : ℝ) : Cartesian.Space p m :=
    axisSection p m (movingOffset m r)

 theorem movingChart_zero (m : ℕ) (r R : ℝ) : movingChart m r R 0=movingOffset m r := by
  simp only [movingChart,map_zero,add_zero]

 theorem movingFullSection_zero (p m : ℕ) (r R : ℝ) :
    movingFullSection p r R (0 : Reduced.Space m)=movingFullBasepoint p m r := by
  rw [movingFullSection,movingChart_zero]
  rfl

 theorem movingFullCoordinates_basepoint {p m : ℕ} {r R : ℝ} (hR : R≠0) (hr : 0≤r) :
    movingFullCoordinates r R (movingFullBasepoint p m r)=0 := by
  rw [movingFullCoordinates,movingFullBasepoint,radialMap_axisSection (p := p) (movingOffset m r) (by change 0≤r;exact hr)]
  rw [←movingChart_zero m r R,movingChart_left hR]

 theorem movingFullToFlat_basepoint {p m : ℕ} {r R : ℝ} (hR : R≠0) (hr : 0≤r) :
    movingFullToFlat r R (movingFullBasepoint p m r)=0 := by
  rw [movingFullToFlat,movingFullCoordinates_basepoint hR hr,map_zero]

 theorem movingFullCoordinates_section {p m : ℕ} {r R : ℝ} (hR : R≠0) (a : Reduced.Space m)
    (ha : 0≤r+R*Reduced.radial a) :
    movingFullCoordinates r R (movingFullSection p r R a)=a := by
  rw [movingFullCoordinates,movingFullSection,radialMap_axisSection _ (by
    rw [movingChart_radial];exact ha),movingChart_left hR]

 theorem movingFullCoordinates_dist_eq {p m : ℕ} {r R : ℝ} (hR : 0<R) (x y : Cartesian.Space p m) :
    @dist (Reduced.Space m) (movingMetricSpace m r R hR).toDist
      (movingFullCoordinates r R x) (movingFullCoordinates r R y)=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist (radialMap x) (radialMap y)/R := by
  rw [movingMetricSpace_dist hR,movingFullCoordinates,movingFullCoordinates,
    movingChart_right hR.ne',movingChart_right hR.ne']

 theorem movingFullCoordinates_dist_le {p m : ℕ} {r R : ℝ} (hR : 0<R) (x y : Cartesian.Space p m) :
    @dist (Reduced.Space m) (movingMetricSpace m r R hR).toDist
      (movingFullCoordinates r R x) (movingFullCoordinates r R y)≤
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y := by
  rw [movingFullCoordinates_dist_eq hR,fullRescaledMetricSpace_dist hR]
  exact div_le_div_of_nonneg_right (radialMap_dist_le x y) hR.le

 theorem movingFullSection_dist {p m : ℕ} {r R : ℝ} (hR : 0<R) (a b : Reduced.Space m)
    (ha : 0≤r+R*Reduced.radial a) (hb : 0≤r+R*Reduced.radial b) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (movingFullSection p r R a) (movingFullSection p r R b)=
        @dist (Reduced.Space m) (movingMetricSpace m r R hR).toDist a b := by
  have ha' : 0≤Reduced.radial (movingChart m r R a) := by rw [movingChart_radial];exact ha
  have hb' : 0≤Reduced.radial (movingChart m r R b) := by rw [movingChart_radial];exact hb
  have hd := axisSection_dist (p := p) (movingChart m r R a) (movingChart m r R b) ha' hb'
  rw [fullRescaledMetricSpace_dist hR,movingMetricSpace_dist hR]
  exact congrArg (fun t : ℝ => t/R) hd

 theorem movingFullCoordinates_radius {p m : ℕ} {r R : ℝ} (hR : R≠0) (q : Cartesian.Space p m) :
    Real.sqrt (Cartesian.radiusSquared q)=r+R*Reduced.radial (movingFullCoordinates r R q) := by
  have h := congrArg Reduced.radial (movingChart_right (m := m) hR r (radialMap q))
  rw [movingChart_radial] at h
  exact h.symm

 theorem radial_abs_le_flat_distance {m : ℕ} (a : Reduced.Space m) :
    |Reduced.radial a|≤@dist (Reduced.Space m) (flatMetricSpace m).toDist 0 a := by
  rw [flatMetricSpace_dist,map_zero,dist_zero_left]
  have he := flatCoordinates_inner a a
  rw [real_inner_self_eq_norm_sq] at he
  have hx : 0≤∑i,a.2.1 i*a.2.1 i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hy : 0≤∑i,a.2.2.1 i*a.2.2.1 i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  nlinarith only [he,hx,hy,mul_self_nonneg a.2.2.2]

#print axioms movingFullCoordinates_basepoint
#print axioms movingFullToFlat_basepoint
#print axioms movingFullCoordinates_section
#print axioms movingFullCoordinates_dist_eq
#print axioms movingFullCoordinates_dist_le
#print axioms movingFullSection_dist
#print axioms movingFullCoordinates_radius
#print axioms radial_abs_le_flat_distance
end
end RicciVerification.Blowdown