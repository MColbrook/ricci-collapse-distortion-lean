module

public import RicciVerification.PointedNativeNorms
public import RicciVerification.MetricLocalInverseDistance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-! Specialization of the genuine compact-ball first-exit comparison to
the actual pointed maps and the two constructed Riemannian path metrics.
The quadratic comparisons and injectivity are explicit bridge inputs;
fixed-compact convergence supplies them in the final continuation step.
No ambient distance comparison is an input. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem ambient_edist_comparison_on_compact_ball {p m : ℕ} {S : ℝ} (hS : 0 < S)
    {C : ℝ≥0} (hC : C ≠ 0) {x y : Cartesian.Space p m} {R : ℝ≥0∞}
    (hcompact : IsCompact
      (@Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x R))
    (hinj : Set.InjOn (sphereMap p m S hS)
      (@Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x R))
    (hbound : ∀ q ∈
      @Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x R,
      ∀ v : Cartesian.Space p m,
        pullbackTensor S q v v ≤ (C : ℝ)^2*Cartesian.metricTensor q v v ∧
        Cartesian.metricTensor q v v ≤ (C : ℝ)^2*pullbackTensor S q v v)
    (hy : @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x y < R)
    (hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*
      @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x y) < R) :
    @edist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toEDist
        (sphereMap p m S hS x) (sphereMap p m S hS y) ≤
      (C : ℝ≥0∞)*@edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x y ∧
    @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x y ≤
      (C : ℝ≥0∞)*@edist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toEDist
        (sphereMap p m S hS x) (sphereMap p m S hS y) := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Compact.metricRiemannianBundle p m S hS
  have hCpos : 0 < (C : ℝ) := by
    exact_mod_cast (show (0 : ℝ≥0) < C from pos_iff_ne_zero.mpr hC)
  have hC2 : 0 < (C : ℝ)^2 := pow_pos hCpos _
  have hlo (q : Cartesian.Space p m) (hq : q ∈ @Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x R)
      (v : Cartesian.Space p m) :
      ((C : ℝ)^2)⁻¹*Cartesian.metricTensor q v v ≤ pullbackTensor S q v v := by
    exact (inv_mul_le_iff₀ hC2).2 ((hbound q hq v).2)
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) 1
      (sphereMap p m S hS) (@Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x R) := fun q =>
    (sphereMap_isLocalDiffeomorphAt_of_lower (p := p) (m := m) (c := ((C : ℝ)^2)⁻¹)
      hS (inv_pos.mpr hC2) q.val (hlo q.val q.property)).of_le
      (by simp)
  have hn (q : Cartesian.Space p m) (hq : q ∈ @Metric.eball (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist x R)
      (u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q) :=
    sphereMap_native_norm_bounds hS C.coe_nonneg q
      (hbound q (@Metric.eball_subset_closedEBall R (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toEDist x q hq)) u
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : MetricSpace (Compact.Manifold p m) := Compact.pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Compact.Manifold p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (Compact.pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toUniformSpace
  letI : UniformSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  letI : Dist (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toDist
  letI : EDist (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    Cartesian.cartesianMetricSpace_isRiemannian p m
  letI : IsRiemannianManifold (Compact.model p m) (Compact.Manifold p m) :=
    Compact.pathMetricSpace_isRiemannian p m S hS
  exact Geometry.ambient_edist_two_sided_on_compact_eball hloc hinj hC hcompact
    (fun q hq u => (hn q hq u).1) (fun q hq u => (hn q hq u).2)
    (Metric.mem_eball'.2 hy) hgap

#print axioms ambient_edist_comparison_on_compact_ball

end
end RicciVerification.Pointed
