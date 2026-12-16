module

public import RicciVerification.CompactMetric
public import RicciVerification.Completeness
public import Mathlib.Analysis.Normed.Module.Connected

/-! The genuine finite Riemannian path metric on the fixed compact sphere
product, with its original topology and actual metric completeness. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem connected_manifold (p m : ℕ) : ConnectedSpace (Manifold p m) := by
  have hpRank : 1 < Module.rank ℝ (PoleAmbient p) := by
    rw [← Module.finrank_eq_rank]
    simp only [PoleAmbient, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show 1 < p + 2 by omega)
  have hmRank : 1 < Module.rank ℝ (HopfAmbient m) := by
    rw [← Module.finrank_eq_rank, TauCeti.finrank_real_euclideanSpace_complex]
    exact_mod_cast (show 1 < 2 * m + 1 + 1 by omega)
  letI : ConnectedSpace (PoleSphere p) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hpRank (0 : PoleAmbient p) (by norm_num : (0 : ℝ) ≤ 1))
  letI : ConnectedSpace (HopfSphere m) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hmRank (0 : HopfAmbient m) (by norm_num : (0 : ℝ) ≤ 1))
  infer_instance

@[instance_reducible] def metricRiemannianBundle (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
  ⟨(riemannianMetric p m S hS).toRiemannianMetric⟩

@[instance_reducible] def pathEMetricSpace (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    EMetricSpace (Manifold p m) :=
  letI := metricRiemannianBundle p m S hS
  letI : IsContinuousRiemannianBundle
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
    Bundle.instIsContinuousRiemannianBundle (riemannianMetric p m S hS).toContinuousRiemannianMetric
  EMetricSpace.ofRiemannianMetric (model p m) (Manifold p m)

@[instance_reducible] def pathMetricSpace (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    MetricSpace (Manifold p m) :=
  letI : EMetricSpace (Manifold p m) := pathEMetricSpace p m S hS
  letI : ConnectedSpace (Manifold p m) := connected_manifold p m
  EMetricSpace.toMetricSpace (Cartesian.connected_edist_ne_top (E := Manifold p m))

theorem pathMetricSpace_edist_eq (p m : ℕ) (S : ℝ) (hS : 0 < S) (x y : Manifold p m) :
    letI := metricRiemannianBundle p m S hS
    @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist x y =
      Manifold.riemannianEDist (model p m) x y := rfl

theorem pathMetricSpace_topology (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    (pathMetricSpace p m S hS).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Manifold p m)) := rfl

theorem pathMetricSpace_isRiemannian (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    letI := metricRiemannianBundle p m S hS
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    IsRiemannianManifold (model p m) (Manifold p m) := by
  letI := metricRiemannianBundle p m S hS
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  exact ⟨fun _ _ => rfl⟩

theorem pathMetricSpace_complete (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    @CompleteSpace (Manifold p m) (pathMetricSpace p m S hS).toUniformSpace := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : CompactSpace (Manifold p m) := inferInstance
  infer_instance

#print axioms connected_manifold
#print axioms pathMetricSpace
#print axioms pathMetricSpace_edist_eq
#print axioms pathMetricSpace_topology
#print axioms pathMetricSpace_isRiemannian
#print axioms pathMetricSpace_complete

end
end RicciVerification.Compact
