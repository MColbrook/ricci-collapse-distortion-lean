module

public import RicciVerification.MovingPolarAmbientDistance
public import RicciVerification.MovingPolarConvergence
public import RicciVerification.BlowdownDistanceError
import Mathlib.Tactic.Linarith

/-! True ambient distance comparison in the finite positive-sphere regime.
Uniform bounds on the fourfold enlarged genuine product ball are converted
by compact-ball first exit to all-pairs ambient bounds on the original
ball. No ambient distance comparison is an input. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingPolar_distance_factor_on_ball {p m : ℕ} (hp : p≠0) {r R σ T : ℝ}
    (hR : 0<R) (hσ : 0<σ) (hT : 0<T) {C : ℝ≥0} (hC : C≠0) (hCu : (C : ℝ)≤11/10)
    (b : SphereProductSpace p m)
    (hpos : ∀q∈@Metric.closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (4*T),
      0<Reduced.radial (movingSphereBase m r R q.1))
    (hbound : ∀q∈@Metric.closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (4*T),
      ∀v : TangentSpace (sphereProductModel p m) q,
      movingPolarEnergy r R q v v≤(C : ℝ)^2*(sphereProductMetric p m σ hσ).inner q v v ∧
      (sphereProductMetric p m σ hσ).inner q v v≤(C : ℝ)^2*movingPolarEnergy r R q v v)
    {x y : SphereProductSpace p m}
    (hx : x∈@Metric.closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b T)
    (hy : y∈@Metric.closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b T) :
    @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (movingPolarMap p m r R x) (movingPolarMap p m r R y)≤
      (C : ℝ)*@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y ∧
    @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y≤
      (C : ℝ)*@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingPolarMap p m r R x) (movingPolarMap p m r R y) := by
  letI : MetricSpace (SphereProductSpace p m) := sphereProductPathMetric hp m σ hσ
  letI : PseudoMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
  letI : PseudoEMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
  letI : EDist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toEDist
  letI : Dist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toDist
  have hx0 : dist b x≤T := by simpa only [Metric.mem_closedBall,dist_comm] using hx
  have hy0 : dist b y≤T := by simpa only [Metric.mem_closedBall,dist_comm] using hy
  have hxy : dist x y≤2*T := by
    have ht := dist_triangle x b y
    rw [dist_comm x b] at ht
    linarith only [ht,hx0,hy0]
  have hsub : Metric.closedEBall x (ENNReal.ofReal (3*T))⊆
      @Metric.closedBall (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (4*T) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0≤3*T)]
    intro q hq
    have hxq : dist x q≤3*T := by simpa only [Metric.mem_closedBall,dist_comm] using hq
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    exact (dist_triangle b x q).trans (by linarith only [hx0,hxq])
  have hc : IsCompact (Metric.closedEBall x (ENNReal.ofReal (3*T))) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0≤3*T)]
    exact sphereProduct_closedBall_isCompact hp hσ x (3*T)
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
  have hh := movingPolarMap_ambient_edist_on_compact_ball hp hR hσ hC hc
    (fun q hq => hpos q (hsub hq)) (fun q hq => hbound q (hsub hq)) hnear hgap
  have hf : @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist x y≠⊤ :=
    @edist_ne_top (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x y
  have hg : @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (movingPolarMap p m r R x) (movingPolarMap p m r R y)≠⊤ :=
    @edist_ne_top (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace _ _
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) hh.1
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg) hh.2
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hu hl
  rw [@edist_dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace,
    @edist_dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x y),
    ENNReal.toReal_ofReal (@dist_nonneg (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace _ _)] at hu hl
  exact ⟨hu,hl⟩

 theorem movingPolarDistance_eventually_factor_on_ball {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} (hp : p≠0) {σ T : ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ)) (hσ : 0<σ) (hT : 0<T)
    {C : ℝ≥0} (hC : 1<(C : ℝ)) (hCu : (C : ℝ)≤11/10) (b : SphereProductSpace p m) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∀x∈@Metric.closedBall (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b T,
      ∀y∈@Metric.closedBall (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b T,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingPolarMap p m (r i) (scale i) x) (movingPolarMap p m (r i) (scale i) y)≤
        (C : ℝ)*@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y ∧
      @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y≤
        (C : ℝ)*@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
          (movingPolarMap p m (r i) (scale i) x) (movingPolarMap p m (r i) (scale i) y) := by
  have hK := sphereProduct_closedBall_isCompact hp hσ b (4*T)
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  have hne := (hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h => h.ne'
  filter_upwards [movingPolarEnergy_eventually_factor_on_compact hr hrel hne hf hσ hC hK,
    movingPolar_eventually_positive_on_compact hescape hK] with i hi hpos hR x hx y hy
  exact movingPolar_distance_factor_on_ball hp hR hσ hT
    (by exact_mod_cast (ne_of_gt (show (0 : ℝ)<C by linarith only [hC]))) hCu b (hpos hR) (hi hR) hx hy

#print axioms movingPolar_distance_factor_on_ball
#print axioms movingPolarDistance_eventually_factor_on_ball
end
end RicciVerification.Blowdown
