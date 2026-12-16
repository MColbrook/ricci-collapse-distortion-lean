module

public import RicciVerification.FlatBlowdownMetric
public import RicciVerification.BlowdownFibreDistance
public import RicciVerification.MetricProductSupplied
public import Mathlib.Analysis.Normed.Module.Connected

/-! The genuine finite-sphere escaping target R^(2m+2) x S^p_sigma.
The angular factor is the canonical standard round sphere with smooth
metric sigma^2 g_round. The full metric is the actual Riemannian L2
product, with its exact length distance, original topology, properness
and completeness. Canonical round-distance/product-distance proofs reuse
the pinned Tau Ceti contributors (Apache-2.0), not the subtype chord metric. -/
@[expose] public section
open Bundle Manifold InnerProductGeometry
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance sphereProductDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 theorem roundSphere_connected {p : ℕ} (hp : p≠0) : ConnectedSpace (Cartesian.RoundSphere p) := by
  have hr : 1<Module.rank ℝ (Cartesian.AngularAmbient p) := by
    rw [←Module.finrank_eq_rank]
    simp only [Cartesian.AngularAmbient,finrank_euclideanSpace,Fintype.card_fin]
    exact_mod_cast (show 1<p+1 by omega)
  exact isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0 : Cartesian.AngularAmbient p) (by norm_num : (0 : ℝ)≤1))

 def scaledRoundMetric (p : ℕ) (σ : ℝ) (hσ : 0<σ) :=
    MetricScaling.rescale (Cartesian.roundMetric p) (σ^2) (sq_pos_of_pos hσ)

 @[instance_reducible] def scaledRoundPathMetric {p : ℕ} (hp : p≠0) (σ : ℝ) (hσ : 0<σ) :
    MetricSpace (Cartesian.RoundSphere p) :=
    letI : ConnectedSpace (Cartesian.RoundSphere p) := roundSphere_connected hp
    Geometry.pathMetric (scaledRoundMetric p σ hσ)

 theorem scaledRoundPathMetric_topology {p : ℕ} (hp : p≠0) (σ : ℝ) (hσ : 0<σ) :
    (scaledRoundPathMetric hp σ hσ).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (Cartesian.RoundSphere p)) := rfl

 theorem scaledRoundPathMetric_isRiemannian {p : ℕ} (hp : p≠0) (σ : ℝ) (hσ : 0<σ) :
    letI : RiemannianBundle (TangentSpace (𝓡 p) : Cartesian.RoundSphere p → Type _) :=
      ⟨(scaledRoundMetric p σ hσ).toRiemannianMetric⟩
    letI : PseudoEMetricSpace (Cartesian.RoundSphere p) := (scaledRoundPathMetric hp σ hσ).toPseudoEMetricSpace
    IsRiemannianManifold (𝓡 p) (Cartesian.RoundSphere p) := by
  letI : ConnectedSpace (Cartesian.RoundSphere p) := roundSphere_connected hp
  exact Geometry.pathMetric_isRiemannian (scaledRoundMetric p σ hσ)

 theorem roundMetric_intrinsicEDist {p : ℕ} (hp : p≠0) (x y : Cartesian.RoundSphere p) :
    MetricScaling.intrinsicEDist (Cartesian.roundMetric p) x y=
      ENNReal.ofReal (angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p)) := by
  change Manifold.riemannianEDist (𝓡 p) x y=_
  exact TauCeti.riemannianEDist_sphere hp x y

 theorem scaledRoundPathMetric_dist {p : ℕ} (hp : p≠0) {σ : ℝ} (hσ : 0<σ)
    (x y : Cartesian.RoundSphere p) :
    @dist (Cartesian.RoundSphere p) (scaledRoundPathMetric hp σ hσ).toDist x y=
      σ*angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) := by
  change (MetricScaling.intrinsicEDist (scaledRoundMetric p σ hσ) x y).toReal=_
  rw [scaledRoundMetric,MetricScaling.intrinsicEDist_rescale_sq _ hσ,
    roundMetric_intrinsicEDist hp,←ENNReal.ofReal_mul hσ.le]
  exact ENNReal.toReal_ofReal (mul_nonneg hσ.le (angle_nonneg _ _))

 abbrev SphereProductSpace (p m : ℕ) := FlatSpace m × Cartesian.RoundSphere p
 abbrev sphereProductModel (p m : ℕ) := (𝓘(ℝ,FlatSpace m)).prod (𝓡 p)

 def sphereProductMetric (p m : ℕ) (σ : ℝ) (hσ : 0<σ) :=
    (Geometry.euclideanSmoothMetric (FlatSpace m)).prodTangentSpace (scaledRoundMetric p σ hσ)

 @[instance_reducible] def sphereProductPathMetric {p : ℕ} (hp : p≠0) (m : ℕ) (σ : ℝ) (hσ : 0<σ) :
    MetricSpace (SphereProductSpace p m) :=
    letI : ConnectedSpace (Cartesian.RoundSphere p) := roundSphere_connected hp
    Geometry.pathMetric (sphereProductMetric p m σ hσ)

 theorem sphereProductPathMetric_topology {p : ℕ} (hp : p≠0) (m : ℕ) (σ : ℝ) (hσ : 0<σ) :
    (sphereProductPathMetric hp m σ hσ).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (SphereProductSpace p m)) := rfl

 theorem sphereProductPathMetric_dist {p : ℕ} (hp : p≠0) {m : ℕ} {σ : ℝ} (hσ : 0<σ)
    (x y : SphereProductSpace p m) :
    @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y=
      Real.sqrt ((dist x.1 y.1)^2+(σ*angle (x.2 : Cartesian.AngularAmbient p) (y.2 : Cartesian.AngularAmbient p))^2) := by
  letI : MetricSpace (Cartesian.RoundSphere p) := scaledRoundPathMetric hp σ hσ
  letI : PseudoMetricSpace (Cartesian.RoundSphere p) := (scaledRoundPathMetric hp σ hσ).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.RoundSphere p) := (scaledRoundPathMetric hp σ hσ).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.RoundSphere p) := (scaledRoundPathMetric hp σ hσ).toUniformSpace
  letI : Dist (Cartesian.RoundSphere p) := (scaledRoundPathMetric hp σ hσ).toDist
  letI : EDist (Cartesian.RoundSphere p) := (scaledRoundPathMetric hp σ hσ).toEDist
  have hd := Geometry.intrinsicEDist_euclidean_prod_eq_l2 (scaledRoundMetric p σ hσ)
    (scaledRoundPathMetric_isRiemannian hp σ hσ) x.1 y.1 x.2 y.2
  rw [scaledRoundPathMetric_dist hp hσ] at hd
  have he : @edist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toEDist x y=
      ENNReal.ofReal (Real.sqrt ((dist x.1 y.1)^2+
        (σ*angle (x.2 : Cartesian.AngularAmbient p) (y.2 : Cartesian.AngularAmbient p))^2)) := hd
  rw [@edist_dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace] at he
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (@dist_nonneg (SphereProductSpace p m)
    (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x y),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using ht

 theorem sphereProduct_first_dist_le {p : ℕ} (hp : p≠0) {m : ℕ} {σ : ℝ} (hσ : 0<σ)
    (x y : SphereProductSpace p m) :
    dist x.1 y.1≤@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y := by
  rw [sphereProductPathMetric_dist hp hσ]
  have hs : 0≤(σ*angle (x.2 : Cartesian.AngularAmbient p) (y.2 : Cartesian.AngularAmbient p))^2 := sq_nonneg _
  exact Real.le_sqrt_of_sq_le (by nlinarith only [hs])

 theorem sphereProduct_closedBall_isCompact {p : ℕ} (hp : p≠0) {m : ℕ} {σ : ℝ} (hσ : 0<σ)
    (x : SphereProductSpace p m) (T : ℝ) :
    IsCompact (@Metric.closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x T) := by
  have hprod : IsCompact (Metric.closedBall x.1 T ×ˢ (Set.univ : Set (Cartesian.RoundSphere p))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  have hcl : IsClosed (@Metric.closedBall (SphereProductSpace p m)
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x T) :=
    @Metric.isClosed_closedBall (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x T
  apply hprod.of_isClosed_subset hcl
  intro q hq
  refine ⟨?_,Set.mem_univ _⟩
  exact (sphereProduct_first_dist_le hp hσ q x).trans hq

 theorem sphereProductPathMetric_proper {p : ℕ} (hp : p≠0) (m : ℕ) {σ : ℝ} (hσ : 0<σ) :
    @ProperSpace (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace := by
  letI : PseudoMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
  exact ⟨fun x T => sphereProduct_closedBall_isCompact hp hσ x T⟩

 theorem sphereProductPathMetric_complete {p : ℕ} (hp : p≠0) (m : ℕ) {σ : ℝ} (hσ : 0<σ) :
    @CompleteSpace (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toUniformSpace :=
    @complete_of_proper (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
      (sphereProductPathMetric_proper hp m hσ)

#print axioms roundMetric_intrinsicEDist
#print axioms scaledRoundPathMetric_dist
#print axioms sphereProductPathMetric_dist
#print axioms sphereProduct_first_dist_le
#print axioms sphereProductPathMetric_proper
#print axioms sphereProductPathMetric_complete
end
end RicciVerification.Blowdown