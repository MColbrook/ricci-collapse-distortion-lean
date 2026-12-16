module

public import RicciVerification.FlatBlowdownMetric
public import RicciVerification.SuppliedMetricLocalDistance
import Mathlib.Tactic.Linarith

/-! Two-sided ambient comparison with the actual Euclidean limiting metric
on a closed ball, using bounds on its fourfold enlargement. The lower
estimate uses genuine compact-ball first exit in the supplied metric
bridge. No control of global moving paths is assumed. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff ENNReal Manifold NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem flatMetric_ambient_edist_bounds_on_ball {m : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (TangentSpace 𝓘(ℝ,Reduced.Space m) : Reduced.Space m → Type _))
    {T : ℝ} (hT : 0<T) {C : ℝ≥0} (hC : C≠0) (hCu : (C : ℝ)≤11/10)
    (hbound : ∀q∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 (4*T),
      ∀v : TangentSpace 𝓘(ℝ,Reduced.Space m) q,
        g.inner q v v≤(C : ℝ)^2*(flatRiemannianMetric m).inner q v v ∧
        (flatRiemannianMetric m).inner q v v≤(C : ℝ)^2*g.inner q v v)
    {x y : Reduced.Space m}
    (hx : x∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 T)
    (hy : y∈@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 T) :
    MetricScaling.intrinsicEDist g x y≤(C : ℝ≥0∞)*MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y ∧
    MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y≤(C : ℝ≥0∞)*MetricScaling.intrinsicEDist g x y := by
  letI : MetricSpace (Reduced.Space m) := flatMetricSpace m
  letI : PseudoMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Reduced.Space m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (flatMetricSpace m).toPseudoEMetricSpace
  letI : UniformSpace (Reduced.Space m) := (flatMetricSpace m).toUniformSpace
  letI : Dist (Reduced.Space m) := (flatMetricSpace m).toDist
  letI : EDist (Reduced.Space m) := (flatMetricSpace m).toEDist
  have he (a b : Reduced.Space m) : MetricScaling.intrinsicEDist (flatRiemannianMetric m) a b=edist a b :=
    (flatMetricSpace_edist_eq m a b).symm
  have hx0 : dist (0 : Reduced.Space m) x≤T := by
    simpa only [Metric.mem_closedBall,dist_comm] using hx
  have hy0 : dist (0 : Reduced.Space m) y≤T := by
    simpa only [Metric.mem_closedBall,dist_comm] using hy
  have hxy : dist x y≤2*T := by
    have h := dist_triangle x (0 : Reduced.Space m) y
    rw [dist_comm x 0] at h
    linarith
  have hsub : Metric.closedEBall x (ENNReal.ofReal (3*T))⊆
      @Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace 0 (4*T) := by
    rw [Metric.closedEBall_ofReal (by positivity : 0≤3*T)]
    intro q hq
    have hxq : dist x q≤3*T := by simpa only [Metric.mem_closedBall,dist_comm] using hq
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    exact (dist_triangle 0 x q).trans (by linarith)
  have hc : IsCompact {q : Reduced.Space m | MetricScaling.intrinsicEDist (flatRiemannianMetric m) x q≤ENNReal.ofReal (3*T)} := by
    simp only [he]
    have hset : {q : Reduced.Space m | edist x q≤ENNReal.ofReal (3*T)}=
        Metric.closedEBall x (ENNReal.ofReal (3*T)) := by
      ext q
      exact Metric.mem_closedEBall'.symm
    rw [hset]
    rw [Metric.closedEBall_ofReal (by positivity : 0≤3*T)]
    exact flatMetricSpace_closedBall_isCompact m x (3*T)
  have hnear : MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y<ENNReal.ofReal (3*T) := by
    rw [he,edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<3*T)).mpr
    linarith
  have hCsq : (C : ℝ)^2≤121/100 := by
    have h := pow_le_pow_left₀ C.coe_nonneg hCu 2
    norm_num at h
    exact h
  have hprod : (C : ℝ)^2*dist x y≤(121/100 : ℝ)*(2*T) :=
    (mul_le_mul_of_nonneg_right hCsq dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y)<ENNReal.ofReal (3*T) := by
    rw [he,edist_dist]
    simp only [←ENNReal.ofReal_coe_nnreal]
    rw [←ENNReal.ofReal_mul C.coe_nonneg,←ENNReal.ofReal_mul C.coe_nonneg]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<3*T)).mpr
    nlinarith only [hprod,hT]
  exact Geometry.suppliedMetric_ambient_edist_two_sided (flatRiemannianMetric m) g hC hc
    (fun q hq v => hbound q (hsub (Metric.eball_subset_closedEBall (by
      rw [Metric.mem_eball',←he]
      exact hq))) v) hnear hgap

#print axioms flatMetric_ambient_edist_bounds_on_ball
end
end RicciVerification.Blowdown