module

public import RicciVerification.PositiveRicci
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! Realization on the literal standard Euclidean vector space.
The continuous linear equivalence is obtained from the proved dimension
identity, and its actual pullback metric and path distance are used. The
canonical naturality and distance theorems are reused from the pinned
Tau Ceti contributors (Apache-2.0); finite-dimensional linear equivalence
and induced metrics reuse Mathlib contributors (Apache-2.0).
This supplies the coordinate-transport part of Theorem 1.1; no missing
limit or nonembedding theorem is included in this component. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.EuclideanRealization
noncomputable section

abbrev Space (p m : ℕ) := EuclideanSpace ℝ (Fin (p+2*m+2))

theorem dimension (p m : ℕ) :
    Module.finrank ℝ (Space p m) = Module.finrank ℝ (Cartesian.Space p m) := by
  simp only [Space,finrank_euclideanSpace_fin,Cartesian.Space,Module.finrank_prod,
    Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  omega

def coordinates (p m : ℕ) : Space p m ≃L[ℝ] Cartesian.Space p m :=
  ContinuousLinearEquiv.ofFinrankEq (dimension p m)

def diffeomorph (p m : ℕ) : Space p m ≃ₘ[ℝ] Cartesian.Space p m :=
  (coordinates p m).toDiffeomorph

theorem smooth (p m : ℕ) : ContMDiff 𝓘(ℝ,Space p m) 𝓘(ℝ,Cartesian.Space p m)
    (∞+1) (diffeomorph p m) := by
  simpa using (diffeomorph p m).contMDiff

theorem invertible (p m : ℕ) (x : Space p m) :
    (mfderiv 𝓘(ℝ,Space p m) 𝓘(ℝ,Cartesian.Space p m) (diffeomorph p m) x).IsInvertible :=
  (diffeomorph p m).isInvertible_mfderiv (x := x) (by simp)

def metric (p m : ℕ) := (Cartesian.riemannianMetric p m).pullback
  (diffeomorph p m) (smooth p m) (fun x => (invertible p m x).injective)

@[instance_reducible] def metricSpace (p m : ℕ) : MetricSpace (Space p m) :=
  @MetricSpace.induced (Space p m) (Cartesian.Space p m)
    (diffeomorph p m) (diffeomorph p m).injective (Cartesian.cartesianMetricSpace p m)

theorem metricSpace_topology (p m : ℕ) :
    (metricSpace p m).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Space p m)) := by
  change TopologicalSpace.induced (diffeomorph p m)
    (Cartesian.cartesianMetricSpace p m).toUniformSpace.toTopologicalSpace = _
  rw [Cartesian.cartesianMetricSpace_topology]
  exact (diffeomorph p m).toHomeomorph.induced_eq

theorem metricSpace_edist_eq (p m : ℕ) (x y : Space p m) :
    @edist (Space p m) (metricSpace p m).toEDist x y =
      letI : RiemannianBundle (fun x : Space p m => TangentSpace 𝓘(ℝ,Space p m) x) :=
        ⟨(metric p m).toRiemannianMetric⟩
      riemannianEDist 𝓘(ℝ,Space p m) x y := by
  letI : RiemannianBundle (fun x : Space p m => TangentSpace 𝓘(ℝ,Space p m) x) :=
    ⟨(metric p m).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : Cartesian.Space p m =>
      TangentSpace 𝓘(ℝ,Cartesian.Space p m) q) :=
    ⟨(Cartesian.riemannianMetric p m).toRiemannianMetric⟩
  change @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist
    (diffeomorph p m x) (diffeomorph p m y) = _
  rw [Cartesian.cartesianMetricSpace_edist_eq]
  simpa only [ContMDiffRiemannianMetric.coe_pullbackRiemannianIsometry] using
    ((Cartesian.riemannianMetric p m).pullbackRiemannianIsometry
    (diffeomorph p m) (smooth p m) (fun x => (invertible p m x).injective)).riemannianEDist_eq x y

theorem metricSpace_complete (p m : ℕ) :
    @CompleteSpace (Space p m) (metricSpace p m).toUniformSpace := by
  letI : PseudoEMetricSpace (Space p m) := (metricSpace p m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) :=
    (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : UniformSpace (Space p m) := (metricSpace p m).toUniformSpace
  letI : UniformSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toUniformSpace
  letI : EDist (Space p m) := (metricSpace p m).toEDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  let e : Space p m ≃ᵢ Cartesian.Space p m :=
    { toEquiv := (diffeomorph p m).toEquiv
      isometry_toFun := @MetricSpace.isometry_induced (Space p m) (Cartesian.Space p m)
        (diffeomorph p m) (diffeomorph p m).injective (Cartesian.cartesianMetricSpace p m) }
  exact e.completeSpace_iff.mpr (Cartesian.cartesianMetricSpace_complete p m)

theorem positiveRicci {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2)
    (x : Space p m) (v : TangentSpace 𝓘(ℝ,Space p m) x) (hv : v ≠ 0) :
    0 < (metric p m).ricciTensor x v v := by
  have hne : mfderiv 𝓘(ℝ,Space p m) 𝓘(ℝ,Cartesian.Space p m)
      (diffeomorph p m) x v ≠ 0 := by
    exact fun h => hv ((invertible p m x).injective (by simpa using h))
  have h := Cartesian.riemannianMetric_ricciTensor_positive hp hm
    (diffeomorph p m x) _ hne
  have he := (Cartesian.riemannianMetric p m).ricciTensor_pullback_of_isInvertible
    (smooth p m) (invertible p m) x v v
  have he' : (metric p m).ricciTensor x v v =
      (Cartesian.riemannianMetric p m).ricciTensor (diffeomorph p m x)
        (mfderiv 𝓘(ℝ,Space p m) 𝓘(ℝ,Cartesian.Space p m) (diffeomorph p m) x v)
        (mfderiv 𝓘(ℝ,Space p m) 𝓘(ℝ,Cartesian.Space p m) (diffeomorph p m) x v) := by
    simpa only [metric,ContMDiffRiemannianMetric.ricciTensor_def] using he
  rw [he']
  exact h

#print axioms dimension
#print axioms metricSpace_topology
#print axioms metricSpace_edist_eq
#print axioms metricSpace_complete
#print axioms positiveRicci

end
end RicciVerification.EuclideanRealization
