module

public import RicciVerification.PointedAmbientComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Uniform ambient comparison on a genuine closed source ball, from
comparison and injectivity on its fourfold enlargement. The proof uses
the actual source properness and canonical compact-ball first exit. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 500000

namespace RicciVerification.Pointed
noncomputable section

variable {p m : ℕ}

 theorem ambient_dist_comparison_on_closedBall {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    {C : ℝ≥0} (hC : C ≠ 0) (hCu : (C : ℝ) ≤ 11/10)
    (hinj : Set.InjOn (sphereMap p m S hS) ((@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 (4*T)))
    (hbound : ∀ q ∈ (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 (4*T), ∀ v : Cartesian.Space p m,
      pullbackTensor S q v v ≤ (C : ℝ)^2*Cartesian.metricTensor q v v ∧
      Cartesian.metricTensor q v v ≤ (C : ℝ)^2*pullbackTensor S q v v) :
    ∀ x ∈ (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 T, ∀ y ∈ (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 T,
      @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toDist
          (sphereMap p m S hS x) (sphereMap p m S hS y) ≤ (C : ℝ)*(@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist) x y ∧
      (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist) x y ≤ (C : ℝ)*@dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toDist
        (sphereMap p m S hS x) (sphereMap p m S hS y) := by
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : ProperSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace_proper p m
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
  intro x hx y hy
  have hx0 : dist (0 : Cartesian.Space p m) x ≤ T := by
    simpa only [Metric.mem_closedBall,dist_comm] using hx
  have hy0 : dist (0 : Cartesian.Space p m) y ≤ T := by
    simpa only [Metric.mem_closedBall,dist_comm] using hy
  have hxy : dist x y ≤ 2*T := by
    have h := dist_triangle x (0 : Cartesian.Space p m) y
    rw [dist_comm x 0] at h
    linarith
  have hsub : Metric.closedEBall x (ENNReal.ofReal (3*T)) ⊆ (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 (4*T) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0 ≤ 3*T)]
    intro q hq
    have hxq : dist x q ≤ 3*T := by
      simpa only [Metric.mem_closedBall,dist_comm] using hq
    apply Metric.mem_closedBall.2
    rw [dist_comm]
    exact (dist_triangle 0 x q).trans (by linarith)
  have hcompact : IsCompact (Metric.closedEBall x (ENNReal.ofReal (3*T))) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0 ≤ 3*T)]
    exact isCompact_closedBall x (3*T)
  have hnear : edist x y < ENNReal.ofReal (3*T) := by
    rw [edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3*T)).2
    linarith
  have hCsq : (C : ℝ)^2 ≤ 121/100 := by
    have h := pow_le_pow_left₀ C.coe_nonneg hCu 2
    norm_num at h
    exact h
  have hprod : (C : ℝ)^2*dist x y ≤ (121/100 : ℝ)*(2*T) :=
    (mul_le_mul_of_nonneg_right hCsq dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*edist x y) < ENNReal.ofReal (3*T) := by
    rw [edist_dist]
    simp only [← ENNReal.ofReal_coe_nnreal]
    rw [← ENNReal.ofReal_mul C.coe_nonneg,← ENNReal.ofReal_mul C.coe_nonneg]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3*T)).2
    nlinarith only [hprod,hT]
  obtain ⟨hu,hl⟩ := ambient_edist_comparison_on_compact_ball hS hC hcompact
    (hinj.mono hsub) (fun q hq v => hbound q (hsub hq) v) hnear hgap
  have hu' := ENNReal.toReal_mono (by finiteness) hu
  have hl' := ENNReal.toReal_mono (by finiteness) hl
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hu' hl'
  rw [@edist_dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace,
    @edist_dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg _ (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace x y),
    ENNReal.toReal_ofReal (@dist_nonneg _ (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace
      (sphereMap p m S hS x) (sphereMap p m S hS y))] at hu' hl'
  exact ⟨hu',hl'⟩

#print axioms ambient_dist_comparison_on_closedBall

end
end RicciVerification.Pointed
