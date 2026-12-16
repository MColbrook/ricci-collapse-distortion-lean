module

public import RicciVerification.InfiniteMovingNativeBounds
public import RicciVerification.InfiniteMovingLocalDiffeomorph
public import RicciVerification.MetricLocalInverseDistance
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! True ambient distance and ball-preimage bridges for the full-source
infinite-sphere maps. The domain is literal standard Euclidean space;
the source metric is exactly d_g/R with its actual smooth rescaling.
This adapts the already checked MovingPolarAmbientDistance construction
by the source-inventory AI agent. Canonical compact-ball first-exit and
local-coverage proofs reuse the pinned Tau Ceti contributors (Apache-2.0).
No ambient distance or coverage conclusion is a supplier assumption. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

private theorem infiniteMoving_localDiffeomorphOn_ball {p m : ℕ} {r R C : ℝ}
    (hr : 0<r) (hR : 0<R) {b : InfiniteFlatSpace p m} {B : ℝ≥0∞}
    (hpos : ∀q∈Metric.closedEBall b B,
      0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hbound : ∀q∈Metric.closedEBall b B,∀u : InfiniteFlatSpace p m,
      infiniteMovingTensor p m r R q u u≤C ^ 2* inner ℝ u u ∧
      inner ℝ u u≤C ^ 2* infiniteMovingTensor p m r R q u u) :
    IsLocalDiffeomorphOn 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) 1
      (infiniteMovingMap p m r R) (Metric.closedEBall b B) := by
  intro q
  obtain ⟨φ,hq,hφ⟩ := infiniteMovingMap_isLocalDiffeomorphAt_of_factor
    (p := p) (m := m) (C := C) hr hR q.val (hpos q.val q.property)
    (fun u => (hbound q.val q.property u).2)
  exact ⟨{ toPartialEquiv := φ.toPartialEquiv
           open_source := φ.open_source
           open_target := φ.open_target
           contMDiffOn_toFun := φ.contMDiffOn_toFun.of_le (by simp)
           contMDiffOn_invFun := φ.contMDiffOn_invFun.of_le (by simp) },hq,hφ⟩

 theorem infiniteMovingMap_ambient_edist_on_compact_ball {p m : ℕ} {r R : ℝ}
    (hr : 0<r) (hR : 0<R) {C : ℝ≥0} (hC : C≠0)
    {x y : InfiniteFlatSpace p m} {B : ℝ≥0∞}
    (hcompact : IsCompact (Metric.closedEBall x B))
    (hpos : ∀q∈Metric.closedEBall x B,
      0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hbound : ∀q∈Metric.closedEBall x B,∀u : InfiniteFlatSpace p m,
      infiniteMovingTensor p m r R q u u≤(C : ℝ)^2* inner ℝ u u ∧
      inner ℝ u u≤(C : ℝ)^2* infiniteMovingTensor p m r R q u u)
    (hy : edist x y<B) (hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*edist x y)<B) :
    @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (infiniteMovingMap p m r R x) (infiniteMovingMap p m r R y)≤(C : ℝ≥0∞)*edist x y ∧
    edist x y≤(C : ℝ≥0∞)*@edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (infiniteMovingMap p m r R x) (infiniteMovingMap p m r R y) := by
  letI := fullRescaledRiemannianBundle p m hR
  letI : MetricSpace (Cartesian.Space p m) := fullRescaledMetricSpace p m hR
  letI : PseudoMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toDist
  letI : EDist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    fullRescaledMetricSpace_isRiemannian p m hR
  have hloc := infiniteMoving_localDiffeomorphOn_ball hr hR hpos hbound
  have hinj : Set.InjOn (infiniteMovingMap p m r R) (Metric.closedEBall x B) :=
    (infiniteMovingMap_injOn_positive (p := p) (m := m) hr hR.ne').mono (fun q hq => hpos q hq)
  have hn (q : InfiniteFlatSpace p m) (hq : q∈Metric.eball x B)
      (v : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q) :=
    infiniteMovingMap_native_norm_bounds (p := p) (m := m) hr hR C.coe_nonneg q
      (hpos q (Metric.eball_subset_closedEBall hq)) (hbound q (Metric.eball_subset_closedEBall hq)) v
  exact Geometry.ambient_edist_two_sided_on_compact_eball hloc hinj hC hcompact
    (fun q hq v => (hn q hq v).1) (fun q hq v => (hn q hq v).2)
    (Metric.mem_eball'.mpr hy) hgap

 theorem infiniteMovingMap_exists_preimage_ball {p m : ℕ} {r R : ℝ}
    (hr : 0<r) (hR : 0<R) {C : ℝ≥0} (hC : C≠0)
    {b : InfiniteFlatSpace p m} {x : Cartesian.Space p m} {B t : ℝ≥0∞}
    (hcompact : IsCompact (Metric.closedEBall b B))
    (hpos : ∀q∈Metric.closedEBall b B,
      0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hbound : ∀q∈Metric.closedEBall b B,∀u : InfiniteFlatSpace p m,
      infiniteMovingTensor p m r R q u u≤(C : ℝ)^2* inner ℝ u u ∧
      inner ℝ u u≤(C : ℝ)^2* infiniteMovingTensor p m r R q u u)
    (hgap : (C : ℝ≥0∞)*t≤B)
    (hx : @edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
      (infiniteMovingMap p m r R b) x<t) :
    ∃y : InfiniteFlatSpace p m,edist b y<B ∧ infiniteMovingMap p m r R y=x ∧
      edist b y≤(C : ℝ≥0∞)*@edist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toEDist
        (infiniteMovingMap p m r R b) x := by
  letI := fullRescaledRiemannianBundle p m hR
  letI : MetricSpace (Cartesian.Space p m) := fullRescaledMetricSpace p m hR
  letI : PseudoMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toDist
  letI : EDist (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    fullRescaledMetricSpace_isRiemannian p m hR
  have hloc := infiniteMoving_localDiffeomorphOn_ball hr hR hpos hbound
  have hinj : Set.InjOn (infiniteMovingMap p m r R) (Metric.closedEBall b B) :=
    (infiniteMovingMap_injOn_positive (p := p) (m := m) hr hR.ne').mono (fun q hq => hpos q hq)
  have hn (q : InfiniteFlatSpace p m) (hq : q∈Metric.eball b B)
      (v : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q) :=
    (infiniteMovingMap_native_norm_bounds (p := p) (m := m) hr hR C.coe_nonneg q
      (hpos q (Metric.eball_subset_closedEBall hq)) (hbound q (Metric.eball_subset_closedEBall hq)) v).2
  obtain ⟨y,hy,hmap,hd⟩ := hloc.exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv
    hinj hC hcompact hgap hn (Metric.mem_eball'.mpr hx)
  exact ⟨y,Metric.mem_eball'.mp hy,hmap,hd⟩

#print axioms infiniteMovingMap_ambient_edist_on_compact_ball
#print axioms infiniteMovingMap_exists_preimage_ball
end
end RicciVerification.Blowdown
