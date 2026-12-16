module

public import RicciVerification.ComparisonMetric
public import RicciVerification.MetricPathPresentation
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
public import Mathlib.Analysis.Normed.Module.Connected

/-! Actual complete intrinsic metric presentations of the two comparison
factors; their topologies are the canonical sphere topologies. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

theorem pole_connected (p : ℕ) : ConnectedSpace (PoleSphere p) := by
  have hr : 1 < Module.rank ℝ (PoleAmbient p) := by
    rw [← Module.finrank_eq_rank]
    simp only [PoleAmbient, Compact.PoleAmbient, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show 1 < p+2 by omega)
  exact isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0 : PoleAmbient p) (by norm_num : (0 : ℝ) ≤ 1))

theorem round_connected (m : ℕ) : ConnectedSpace (Compact.HopfSphere m) := by
  have hr : 1 < Module.rank ℝ (Compact.HopfAmbient m) := by
    rw [← Module.finrank_eq_rank, TauCeti.finrank_real_euclideanSpace_complex]
    exact_mod_cast (show 1 < 2*m+1+1 by omega)
  exact isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0 : Compact.HopfAmbient m) (by norm_num : (0 : ℝ) ≤ 1))

@[instance_reducible] def polePathMetricSpace (p : ℕ) (S : ℝ) (hS : 0 < S) : MetricSpace (PoleSphere p) :=
  letI : ConnectedSpace (PoleSphere p) := pole_connected p
  Geometry.pathMetric (poleMetric p S hS)

@[instance_reducible] def roundPathMetricSpace (m : ℕ) : MetricSpace (Compact.HopfSphere m) :=
  letI : ConnectedSpace (Compact.HopfSphere m) := round_connected m
  Geometry.pathMetric (roundMetric m)

theorem polePathMetricSpace_topology (p : ℕ) (S : ℝ) (hS : 0 < S) :
    (polePathMetricSpace p S hS).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (PoleSphere p)) := rfl

theorem roundPathMetricSpace_topology (m : ℕ) :
    (roundPathMetricSpace m).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Compact.HopfSphere m)) := rfl

theorem polePathMetricSpace_isRiemannian (p : ℕ) (S : ℝ) (hS : 0 < S) :
    letI : RiemannianBundle (fun q : PoleSphere p => TangentSpace (𝓡 (p+1)) q) :=
      ⟨(poleMetric p S hS).toRiemannianMetric⟩
    letI : PseudoEMetricSpace (PoleSphere p) := (polePathMetricSpace p S hS).toPseudoEMetricSpace
    IsRiemannianManifold (𝓡 (p+1)) (PoleSphere p) := by
  letI : ConnectedSpace (PoleSphere p) := pole_connected p
  exact Geometry.pathMetric_isRiemannian (poleMetric p S hS)

theorem roundPathMetricSpace_isRiemannian (m : ℕ) :
    letI : RiemannianBundle (fun z : Compact.HopfSphere m => TangentSpace (𝓡 (2*m+1)) z) :=
      ⟨(roundMetric m).toRiemannianMetric⟩
    letI : PseudoEMetricSpace (Compact.HopfSphere m) := (roundPathMetricSpace m).toPseudoEMetricSpace
    IsRiemannianManifold (𝓡 (2*m+1)) (Compact.HopfSphere m) := by
  letI : ConnectedSpace (Compact.HopfSphere m) := round_connected m
  exact Geometry.pathMetric_isRiemannian (roundMetric m)

theorem polePathMetricSpace_complete (p : ℕ) (S : ℝ) (hS : 0 < S) :
    @CompleteSpace (PoleSphere p) (polePathMetricSpace p S hS).toUniformSpace := by
  letI : ConnectedSpace (PoleSphere p) := pole_connected p
  exact Geometry.pathMetric_complete (poleMetric p S hS)

theorem roundPathMetricSpace_complete (m : ℕ) :
    @CompleteSpace (Compact.HopfSphere m) (roundPathMetricSpace m).toUniformSpace := by
  letI : ConnectedSpace (Compact.HopfSphere m) := round_connected m
  exact Geometry.pathMetric_complete (roundMetric m)

end
end RicciVerification.Comparison
