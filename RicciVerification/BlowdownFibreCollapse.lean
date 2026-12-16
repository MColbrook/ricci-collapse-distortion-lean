module

public import RicciVerification.BlowdownFibreDistance
public import RicciVerification.BlowdownCoupling

/-! Every actual source point is close to the completed quotient's
fixed-angle isometric section by the exact paper spherical error.
This includes the collapsed polar axis. The rescaled uniform error
on radius-bounded regions tends to zero by the already proved scalar
warping limit; it is now an actual metric statement. -/
@[expose] public section
open Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

local instance (m : ℕ) : MetricSpace (ClosedBase m) := closedBaseMetric m
local instance (m : ℕ) : PseudoMetricSpace (ClosedBase m) := (closedBaseMetric m).toPseudoMetricSpace
local instance (m : ℕ) : PseudoEMetricSpace (ClosedBase m) := (closedBaseMetric m).toPseudoEMetricSpace

 def axisDirection (p : ℕ) : Cartesian.RoundSphere p :=
    ⟨PiLp.single 2 (0 : Fin (p+1)) (1 : ℝ),by
      simp only [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩

 theorem axisDirection_coordinates (p : ℕ) :
    Cartesian.spatialCoordinates p (axisDirection p : Cartesian.AngularAmbient p)=
      Pi.single (0 : Fin (p+1)) (1 : ℝ) := rfl

 theorem angularMap_apply {p m : ℕ} (a : Cartesian.WarpedBase m) (x : Cartesian.RoundSphere p) :
    angularMap a x=((a.1 : ℝ) • Cartesian.spatialCoordinates p (x : Cartesian.AngularAmbient p),a.2) := rfl

 theorem angularMap_axisDirection {p m : ℕ} (a : Cartesian.WarpedBase m) :
    angularMap a (axisDirection p)=axisSection p m (Cartesian.warpedBaseToReduced a) := by
  rw [angularMap_apply,axisSection_apply,axisDirection_coordinates]
  apply Prod.ext
  · funext i
    by_cases hi : i=0
    · subst i
      simp [Cartesian.warpedBaseToReduced,Cartesian.warpedBaseLinear,
        Cartesian.warpedBaseAmbient,Reduced.radial]
    · simp [hi]
  · rfl

 theorem angularMap_radiusSquared {p m : ℕ} (a : Cartesian.WarpedBase m)
    (x : Cartesian.RoundSphere p) : Cartesian.radiusSquared (angularMap a x)=(a.1 : ℝ)^2 := by
  rw [Cartesian.radiusSquared,angularMap_apply]
  change (∑ i,((a.1 : ℝ)*Cartesian.spatialCoordinates p (x : Cartesian.AngularAmbient p) i)^2)=_
  calc
    _ = (a.1 : ℝ)^2*(∑ i,(Cartesian.spatialCoordinates p (x : Cartesian.AngularAmbient p) i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Cartesian.unitSphere_coordinates_unit,mul_one]

 theorem radialMap_angularMap {p m : ℕ} (a : Cartesian.WarpedBase m)
    (x : Cartesian.RoundSphere p) : radialMap (angularMap a x)=Cartesian.warpedBaseToReduced a := by
  apply Prod.ext
  · funext i
    change Real.sqrt (Cartesian.radiusSquared (angularMap a x))=(a.1 : ℝ)
    rw [angularMap_radiusSquared,Real.sqrt_sq a.1.property.le]
  · rfl

 theorem completedSection_projection {p m : ℕ} (q : Cartesian.Space p m) :
    completedSection p (completedProjection q)=axisSection p m (radialMap q) := by
  unfold completedSection completedProjection
  rw [(completedBaseEquiv m).apply_symm_apply]
  rfl

/-- The actual, axis-inclusive error to the isometric section. -/
 theorem fibre_section_distance {p m : ℕ} (hp : p ≠ 0) (q : Cartesian.Space p m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        q (completedSection p (completedProjection q))≤
      Real.pi*paperF (Real.sqrt (Cartesian.radiusSquared q)) := by
  rw [completedSection_projection]
  by_cases hq : q.1=0
  · have hs : Cartesian.radiusSquared q=0 := by simp [Cartesian.radiusSquared,hq]
    have he : axisSection p m (radialMap q)=q := by
      rw [axisSection_apply]
      apply Prod.ext
      · rw [hq]
        change (Pi.single (0 : Fin (p+1)) (Real.sqrt (Cartesian.radiusSquared q)) : Fin (p+1) → ℝ)=0
        simp [hs]
      · rfl
    rw [he,@dist_self (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace]
    simp [hs,paperF]
  · obtain ⟨a,ha⟩ := Cartesian.warpedPolarAmbientMap_covers_nonaxis
      (⟨q,hq⟩ : Cartesian.nonaxis p m)
    change Cartesian.warpedPolarAmbientMap a=q at ha
    subst q
    change @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (angularMap a.1 a.2) (axisSection p m (radialMap (angularMap a.1 a.2)))≤
        Real.pi*paperF (Real.sqrt (Cartesian.radiusSquared (angularMap a.1 a.2)))
    rw [radialMap_angularMap,←angularMap_axisDirection]
    have h := angularMap_distance_le hp a.1 a.2 (axisDirection p)
    simpa only [angularMap_radiusSquared,Real.sqrt_sq a.1.1.property.le] using h

/-- Exact source fibre error after division by the blowdown scale. -/
 theorem fibre_section_rescaled_bound {p m : ℕ} (hp : p ≠ 0) {R T : ℝ}
    (hR : 0 < R) (q : Cartesian.Space p m)
    (hq : Real.sqrt (Cartesian.radiusSquared q)≤R*T) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        q (completedSection p (completedProjection q))/R≤sphericalError T R := by
  apply (div_le_div_of_nonneg_right (fibre_section_distance hp q) hR.le).trans
  unfold sphericalError
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (paperF_strictMono.monotone hq) Real.pi_pos.le) hR.le

/-- Uniform vanishing of actual spherical-fibre errors on each fixed rescaled radial region. -/
 theorem fibre_section_error_eventually {p m : ℕ} (hp : p ≠ 0) {T ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ q : Cartesian.Space p m,
      Real.sqrt (Cartesian.radiusSquared q)≤R*T →
        @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
          q (completedSection p (completedProjection q))/R<ε := by
  have he := (sphericalError_tendsto_zero hT).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ),he] with R hR he q hq
  exact (fibre_section_rescaled_bound hp hR q hq).trans_lt he

#print axioms angularMap_axisDirection
#print axioms angularMap_radiusSquared
#print axioms fibre_section_distance
#print axioms fibre_section_rescaled_bound
#print axioms fibre_section_error_eventually

end
end RicciVerification.Blowdown