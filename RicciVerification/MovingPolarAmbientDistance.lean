module

public import RicciVerification.MovingPolarNative
public import RicciVerification.MovingPolarInjective
public import RicciVerification.MetricLocalInverseDistance
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Genuine full ambient moving-polar distance and ball-coverage bridges.
The model carries its true Euclidean/round L2 path metric, while the
source carries exactly d_g/R with its actual smooth rescaling. Native
bounds and compact positive-region injectivity are explicit inputs;
canonical compact-ball first exit proves the ambient lower bound and
coverage, without assuming them from local tensor convergence. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section
local instance polarAmbientSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 theorem movingPolarMap_ambient_edist_on_compact_ball {p m : ℕ} (hp : p≠0) {r R σ : ℝ}
    (hR : 0<R) (hσ : 0<σ) {C : ℝ≥0} (hC : C≠0)
    {x y : SphereProductSpace p m} {B : ℝ≥0∞}
    (hcompact : IsCompact (@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist x B))
    (hpos : ∀q∈@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist x B,0<Reduced.radial (movingSphereBase m r R q.1))
    (hbound : ∀q∈@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist x B,∀v : TangentSpace (sphereProductModel p m) q,
      movingPolarEnergy r R q v v≤(C : ℝ)^2*(sphereProductMetric p m σ hσ).inner q v v ∧
      (sphereProductMetric p m σ hσ).inner q v v≤(C : ℝ)^2*movingPolarEnergy r R q v v)
    (hy : @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist x y<B)
    (hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*
      @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist x y)<B) :
    @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (movingPolarMap p m r R x) (movingPolarMap p m r R y)≤
      (C : ℝ≥0∞)*@edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist x y ∧
    @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist x y≤
      (C : ℝ≥0∞)*@edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
        (movingPolarMap p m r R x) (movingPolarMap p m r R y) := by
  letI := sphereProductRiemannianBundle p m σ hσ
  letI := fullRescaledRiemannianBundle p m hR
  letI : MetricSpace (SphereProductSpace p m) := sphereProductPathMetric hp m σ hσ
  letI : PseudoMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
  letI : PseudoEMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (SphereProductSpace p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
  letI : UniformSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toUniformSpace
  letI : Dist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toDist
  letI : EDist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toEDist
  letI : MetricSpace (Cartesian.Space p m) := fullRescaledMetricSpace p m hR
  letI : PseudoMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toDist
  letI : EDist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toEDist
  letI : IsRiemannianManifold (sphereProductModel p m) (SphereProductSpace p m) :=
    sphereProductPathMetric_isRiemannian hp m σ hσ
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    fullRescaledMetricSpace_isRiemannian p m hR
  have hloc : IsLocalDiffeomorphOn (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) 1
      (movingPolarMap p m r R) (Metric.closedEBall x B) := by
    intro q
    obtain ⟨φ,hq,hφ⟩ := movingPolarMap_isLocalDiffeomorphAt hR.ne' q.val (hpos q.val q.property)
    exact ⟨{ toPartialEquiv := φ.toPartialEquiv
             open_source := φ.open_source
             open_target := φ.open_target
             contMDiffOn_toFun := φ.contMDiffOn_toFun.of_le (by simp)
             contMDiffOn_invFun := φ.contMDiffOn_invFun.of_le (by simp) },hq,hφ⟩
  have hinj : Set.InjOn (movingPolarMap p m r R) (Metric.closedEBall x B) :=
    (movingPolarMap_injOn_positive hR.ne').mono (fun q hq => hpos q hq)
  have hn (q : SphereProductSpace p m) (hq : q∈Metric.eball x B)
      (v : TangentSpace (sphereProductModel p m) q) :=
    movingPolarMap_native_norm_bounds hR hσ C.coe_nonneg q
      (hpos q (Metric.eball_subset_closedEBall hq))
      (hbound q (Metric.eball_subset_closedEBall hq)) v
  exact Geometry.ambient_edist_two_sided_on_compact_eball hloc hinj hC hcompact
    (fun q hq v => (hn q hq v).1) (fun q hq v => (hn q hq v).2)
    (Metric.mem_eball'.mpr hy) hgap

 theorem movingPolarMap_exists_preimage_ball {p m : ℕ} (hp : p≠0) {r R σ : ℝ}
    (hR : 0<R) (hσ : 0<σ) {C : ℝ≥0} (hC : C≠0)
    {b : SphereProductSpace p m} {x : Cartesian.Space p m} {B t : ℝ≥0∞}
    (hcompact : IsCompact (@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist b B))
    (hpos : ∀q∈@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist b B,0<Reduced.radial (movingSphereBase m r R q.1))
    (hbound : ∀q∈@Metric.closedEBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toEDist b B,∀v : TangentSpace (sphereProductModel p m) q,
      movingPolarEnergy r R q v v≤(C : ℝ)^2*(sphereProductMetric p m σ hσ).inner q v v ∧
      (sphereProductMetric p m σ hσ).inner q v v≤(C : ℝ)^2*movingPolarEnergy r R q v v)
    (hgap : (C : ℝ≥0∞)*t≤B)
    (hx : @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (movingPolarMap p m r R b) x<t) :
    ∃y : SphereProductSpace p m,
      @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist b y<B ∧
      movingPolarMap p m r R y=x ∧
      @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist b y≤
        (C : ℝ≥0∞)*@edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
          (movingPolarMap p m r R b) x := by
  letI := sphereProductRiemannianBundle p m σ hσ
  letI := fullRescaledRiemannianBundle p m hR
  letI : MetricSpace (SphereProductSpace p m) := sphereProductPathMetric hp m σ hσ
  letI : PseudoMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
  letI : PseudoEMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (SphereProductSpace p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
  letI : UniformSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toUniformSpace
  letI : Dist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toDist
  letI : EDist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toEDist
  letI : MetricSpace (Cartesian.Space p m) := fullRescaledMetricSpace p m hR
  letI : PseudoMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toDist
  letI : EDist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toEDist
  letI : IsRiemannianManifold (sphereProductModel p m) (SphereProductSpace p m) :=
    sphereProductPathMetric_isRiemannian hp m σ hσ
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    fullRescaledMetricSpace_isRiemannian p m hR
  have hloc : IsLocalDiffeomorphOn (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) 1
      (movingPolarMap p m r R) (Metric.closedEBall b B) := by
    intro q
    obtain ⟨φ,hq,hφ⟩ := movingPolarMap_isLocalDiffeomorphAt hR.ne' q.val (hpos q.val q.property)
    exact ⟨{ toPartialEquiv := φ.toPartialEquiv
             open_source := φ.open_source
             open_target := φ.open_target
             contMDiffOn_toFun := φ.contMDiffOn_toFun.of_le (by simp)
             contMDiffOn_invFun := φ.contMDiffOn_invFun.of_le (by simp) },hq,hφ⟩
  have hinj : Set.InjOn (movingPolarMap p m r R) (Metric.closedEBall b B) :=
    (movingPolarMap_injOn_positive hR.ne').mono (fun q hq => hpos q hq)
  have hn (q : SphereProductSpace p m) (hq : q∈Metric.eball b B)
      (v : TangentSpace (sphereProductModel p m) q) :=
    (movingPolarMap_native_norm_bounds hR hσ C.coe_nonneg q
      (hpos q (Metric.eball_subset_closedEBall hq))
      (hbound q (Metric.eball_subset_closedEBall hq)) v).2
  obtain ⟨y,hy,hmap,hd⟩ := hloc.exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv
    hinj hC hcompact hgap hn (Metric.mem_eball'.mpr hx)
  exact ⟨y,Metric.mem_eball'.mp hy,hmap,hd⟩

#print axioms movingPolarMap_ambient_edist_on_compact_ball
#print axioms movingPolarMap_exists_preimage_ball
end
end RicciVerification.Blowdown