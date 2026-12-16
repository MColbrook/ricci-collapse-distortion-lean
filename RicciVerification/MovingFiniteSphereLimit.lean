module

public import RicciVerification.MovingPolarLocalDistance
public import RicciVerification.PointedInverseApproximation
public import RicciVerification.MovingBlowdownFullMaps
import Mathlib.Tactic.Linarith

/-! Genuine finite-positive-sphere escaping approximations. The model-to-source
map has true compact-ball ambient distortion and true ambient ball coverage.
The proved inverse-map criterion gives the exact source-to-model radius-loss
pointed approximation. No metric-limit conclusion is assumed as a supplier. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 def sphereProductBasepoint (p m : ℕ) : SphereProductSpace p m := (0,axisDirection p)

 theorem movingPolarMap_basepoint (p m : ℕ) (r R : ℝ) :
    movingPolarMap p m r R (sphereProductBasepoint p m)=movingFullBasepoint p m r := by
  change signedPolarMap (movingChart m r R ((flatCoordinates m).symm 0),axisDirection p)=_
  rw [map_zero,movingChart_zero]
  rw [movingFullBasepoint,axisSection_apply]
  apply Prod.ext
  · change r • Cartesian.spatialCoordinates p (axisDirection p : Cartesian.AngularAmbient p)=
      Pi.single (0 : Fin (p+1)) r
    rw [axisDirection_coordinates]
    funext j
    by_cases hj : j=0
    · subst j
      simp
    · simp [hj]
  · rfl

 theorem movingPolarDistance_eventually_error_on_ball {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} (hp : p≠0) {σ T ε : ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ)) (hσ : 0<σ)
    (hT : 0<T) (hε : 0<ε) (b : SphereProductSpace p m) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∀x∈@Metric.closedBall (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b T,
      ∀y∈@Metric.closedBall (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b T,
      |@dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
          (movingPolarMap p m (r i) (scale i) x) (movingPolarMap p m (r i) (scale i) y)-
        @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y|<ε := by
  letI : PseudoMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
  let δ : ℝ := min (1/20) (ε/(8*(T+1)))
  have hden : 0<8*(T+1) := by positivity
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hε hden)
  have hδu : δ≤1/20 := min_le_left _ _
  have hδe : δ≤ε/(8*(T+1)) := min_le_right _ _
  let C : ℝ≥0 := ⟨1+δ,by positivity⟩
  have hC : 1<(C : ℝ) := by change 1<1+δ;linarith only [hδ]
  have hCu : (C : ℝ)≤11/10 := by change 1+δ≤11/10;linarith only [hδu]
  filter_upwards [movingPolarDistance_eventually_factor_on_ball hp hscale hescape hf hσ hT hC hCu b]
    with i hi hR x hx y hy
  have hb := hi hR x hx y hy
  have hxy : dist x y≤2*T := by
    have hx0 : dist x b≤T := hx
    have hy0 : dist y b≤T := hy
    have ht := dist_triangle x b y
    rw [dist_comm b y] at ht
    linarith only [ht,hx0,hy0]
  have he := clamp_factor_error (D' := dist x y) (D := dist x y)
    (E' := @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (movingPolarMap p m (r i) (scale i) x) (movingPolarMap p m (r i) (scale i) y))
    (E := @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
      (movingPolarMap p m (r i) (scale i) x) (movingPolarMap p m (r i) (scale i) y))
    (C := (C : ℝ)) (δ := 0) hC.le hxy (by simp) (by simp) hb.1 hb.2
  have hmul : δ*(8*(T+1))≤ε := (le_div_iff₀ hden).mp hδe
  have hsmall : (C-1 : ℝ)*(2*T)<ε := by
    change (1+δ-1)*(2*T)<ε
    nlinarith only [hmul,hδ,hε]
  exact he.trans_lt (by simpa only [mul_zero,zero_add] using hsmall)

 theorem movingPolarMaps_eventually_cover_source_ball {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} (hp : p≠0) {σ T : ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ)) (hσ : 0<σ)
    (hT : 0<T) (b : SphereProductSpace p m) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀x : Cartesian.Space p m,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingPolarMap p m (r i) (scale i) b) x<T →
      ∃y : SphereProductSpace p m,
        @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist b y<2*T ∧
          movingPolarMap p m (r i) (scale i) y=x := by
  let C : ℝ≥0 := 11/10
  have hK := sphereProduct_closedBall_isCompact hp hσ b (4*T)
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  have hne := (hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h => h.ne'
  filter_upwards [movingPolarEnergy_eventually_factor_on_compact hr hrel hne hf hσ
      (by norm_num [C] : 1<(C : ℝ)) hK,
    movingPolar_eventually_positive_on_compact hescape hK] with i hi hpos hR x hx
  have hc : IsCompact (@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist b (ENNReal.ofReal (4*T))) := by
    rw [@Metric.closedEBall_ofReal (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (4*T) (by positivity : 0≤4*T)]
    exact hK
  have hg : (C : ℝ≥0∞)*ENNReal.ofReal T≤ENNReal.ofReal (4*T) := by
    rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    norm_num only [C,NNReal.coe_div,NNReal.coe_ofNat]
    nlinarith only [hT]
  have he : @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (movingPolarMap p m (r i) (scale i) b) x<ENNReal.ofReal T := by
    rw [@edist_dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hx
  have hball : @Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist b (ENNReal.ofReal (4*T))=
      @Metric.closedBall (SphereProductSpace p m)
        (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (4*T) :=
    @Metric.closedEBall_ofReal (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (4*T) (by positivity : 0≤4*T)
  obtain ⟨y,hy,hmap,hd⟩ := movingPolarMap_exists_preimage_ball hp hR hσ
    (by norm_num [C] : C≠0) hc
    (fun q hq => hpos hR q (hball ▸ hq)) (fun q hq => hi hR q (hball ▸ hq)) hg he
  have hfin : @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (movingPolarMap p m (r i) (scale i) b) x≠⊤ :=
    @edist_ne_top (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace _ _
  have hdreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hd
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,
    @edist_dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace,
    @edist_dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toPseudoMetricSpace _ _),
    ENNReal.toReal_ofReal (@dist_nonneg (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace _ _)] at hdreal
  refine ⟨y,?_,hmap⟩
  norm_num only [C,NNReal.coe_div,NNReal.coe_ofNat] at hdreal
  nlinarith only [hdreal,hx,hT]

 theorem escaping_finite_sphere_pointed_approximations {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} (hp : p≠0) {σ : ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ)) (hσ : 0<σ)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∃ψ : Cartesian.Space p m → SphereProductSpace p m,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
          (sphereProductPathMetric hp m σ hσ) (movingFullBasepoint p m (r i))
          (sphereProductBasepoint p m) ψ T ε := by
  letI : PseudoMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
  let b := sphereProductBasepoint p m
  have hT2 : 0<2*T := by positivity
  have he := movingPolarDistance_eventually_error_on_ball hp hscale hescape hf hσ hT2
    (show 0<ε/2 by positivity) b
  have hc := movingPolarMaps_eventually_cover_source_ball hp hscale hescape hf hσ hT b
  have hK := sphereProduct_closedBall_isCompact hp hσ b (2*T)
  filter_upwards [he,hc,movingPolar_eventually_positive_on_compact hescape hK]
    with i hi hci hpos hR
  have hinj : Set.InjOn (movingPolarMap p m (r i) (scale i))
      (@Metric.ball (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (2*T)) := by
    apply (movingPolarMap_injOn_positive hR.ne').mono
    intro q hq
    exact hpos hR q (@Metric.ball_subset_closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace b (2*T) q hq)
  have hall := Geometry.pointedApproximation_of_inverse_ball_cover
    (fullRescaledMetricSpace p m hR) (sphereProductPathMetric hp m σ hσ)
    (movingFullBasepoint p m (r i)) b (movingPolarMap p m (r i) (scale i))
    hT hε (show T≤2*T by linarith only [hT]) (movingPolarMap_basepoint p m (r i) (scale i)) hinj
    (by
      intro x y hx hy
      apply hi hR x _ y _
      · simpa only [Metric.mem_closedBall,dist_comm] using hx.le
      · simpa only [Metric.mem_closedBall,dist_comm] using hy.le)
    (by
      intro x hx
      apply hci hR x
      simpa only [b,movingPolarMap_basepoint] using hx)
  exact hall

#print axioms movingPolarMap_basepoint
#print axioms movingPolarDistance_eventually_error_on_ball
#print axioms movingPolarMaps_eventually_cover_source_ball
#print axioms escaping_finite_sphere_pointed_approximations
end
end RicciVerification.Blowdown
