module

public import RicciVerification.InfiniteMovingAmbientDistance
public import RicciVerification.BlowdownDistanceError
import Mathlib.Tactic.Linarith

/-! Ambient distance factors for the actual infinite-sphere source maps.
The literal Euclidean closed ball of radius 4T controls compact first exit
around every pair in the radius-T ball. This adapts the checked
MovingPolarLocalDistance proof by the source-inventory AI agent.
No global distance or geodesic containment conclusion is an assumption. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 theorem infiniteMoving_distance_factor_on_ball {p m : ℕ} {r R T : ℝ}
    (hr : 0<r) (hR : 0<R) (hT : 0<T) {C : ℝ≥0} (hC : C≠0) (hCu : (C : ℝ)≤11/10)
    (b : InfiniteFlatSpace p m)
    (hpos : ∀q∈Metric.closedBall b (4*T),
      0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hbound : ∀q∈Metric.closedBall b (4*T),
      ∀v : InfiniteFlatSpace p m,
      infiniteMovingTensor p m r R q v v≤(C : ℝ)^2* inner ℝ v v ∧
      inner ℝ v v≤(C : ℝ)^2* infiniteMovingTensor p m r R q v v)
    {x y : InfiniteFlatSpace p m}
    (hx : x∈Metric.closedBall b T)
    (hy : y∈Metric.closedBall b T) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (infiniteMovingMap p m r R x) (infiniteMovingMap p m r R y)≤
      (C : ℝ)*dist x y ∧
    dist x y≤
      (C : ℝ)*@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (infiniteMovingMap p m r R x) (infiniteMovingMap p m r R y) := by
  have hx0 : dist b x≤T := by simpa only [Metric.mem_closedBall,dist_comm] using hx
  have hy0 : dist b y≤T := by simpa only [Metric.mem_closedBall,dist_comm] using hy
  have hxy : dist x y≤2*T := by
    have ht := dist_triangle x b y
    rw [dist_comm x b] at ht
    linarith only [ht,hx0,hy0]
  have hsub : Metric.closedEBall x (ENNReal.ofReal (3*T))⊆
      Metric.closedBall b (4*T) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0≤3*T)]
    intro q hq
    have hxq : dist x q≤3*T := by simpa only [Metric.mem_closedBall,dist_comm] using hq
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    exact (dist_triangle b x q).trans (by linarith only [hx0,hxq])
  have hc : IsCompact (Metric.closedEBall x (ENNReal.ofReal (3*T))) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0≤3*T)]
    exact isCompact_closedBall x (3*T)
  have hnear : edist x y<ENNReal.ofReal (3*T) := by
    rw [edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<3*T)).mpr
    linarith only [hxy,hT]
  have hCsq : (C : ℝ)^2≤121/100 := by
    have hh := pow_le_pow_left₀ C.coe_nonneg hCu 2
    norm_num at hh
    exact hh
  have hprod : (C : ℝ)^2*dist x y≤(121/100 : ℝ)*(2*T) :=
    (mul_le_mul_of_nonneg_right hCsq dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*edist x y)<ENNReal.ofReal (3*T) := by
    rw [edist_dist]
    simp only [←ENNReal.ofReal_coe_nnreal]
    rw [←ENNReal.ofReal_mul C.coe_nonneg,←ENNReal.ofReal_mul C.coe_nonneg]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<3*T)).mpr
    nlinarith only [hprod,hT]
  have hh := infiniteMovingMap_ambient_edist_on_compact_ball hr hR hC hc
    (fun q hq => hpos q (hsub hq)) (fun q hq => hbound q (hsub hq)) hnear hgap
  have hf : edist x y≠⊤ :=
    edist_ne_top x y
  have hg : @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (infiniteMovingMap p m r R x) (infiniteMovingMap p m r R y)≠⊤ :=
    @edist_ne_top (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace _ _
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) hh.1
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg) hh.2
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hu hl
  rw [@edist_dist (InfiniteFlatSpace p m) inferInstance,
    @edist_dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (dist_nonneg (x := x) (y := y)),
    ENNReal.toReal_ofReal (@dist_nonneg (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace _ _)] at hu hl
  exact ⟨hu,hl⟩

 theorem infiniteMovingDistance_eventually_factor_on_ball {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} {T : ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hSphere : Tendsto (fun i => paperF (r i)/scale i) l atTop) (hT : 0<T)
    {C : ℝ≥0} (hC : 1<(C : ℝ)) (hCu : (C : ℝ)≤11/10) (b : InfiniteFlatSpace p m) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∀x∈Metric.closedBall b T,∀y∈Metric.closedBall b T,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (infiniteMovingMap p m (r i) (scale i) x) (infiniteMovingMap p m (r i) (scale i) y)≤
        (C : ℝ)*dist x y ∧
      dist x y≤(C : ℝ)*@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (infiniteMovingMap p m (r i) (scale i) x) (infiniteMovingMap p m (r i) (scale i) y) := by
  have hK := isCompact_closedBall b (4*T)
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  have hne := (hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h => h.ne'
  filter_upwards [infiniteMovingTensor_eventually_factor_on_compact p m hr hrel hSphere hne hK hC,
    infiniteMoving_eventually_positive_on_compact p m hescape hK,
    hr.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hpos hri hR x hx y hy
  exact infiniteMoving_distance_factor_on_ball hri hR hT
    (by exact_mod_cast (ne_of_gt (show (0 : ℝ)<C by linarith only [hC]))) hCu b (hpos hR) hi hx hy

#print axioms infiniteMoving_distance_factor_on_ball
#print axioms infiniteMovingDistance_eventually_factor_on_ball
end
end RicciVerification.Blowdown
