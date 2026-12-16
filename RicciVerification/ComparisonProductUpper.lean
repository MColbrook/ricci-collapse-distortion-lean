module

public import RicciVerification.ComparisonFactorProjection
public import RicciVerification.ComparisonEmbeddingAlgebra
public import RicciVerification.MetricProductDistance

/-! The genuine comparison product distance has the sharp Euclidean
factor upper bound. The round factor is compared with its ambient chord
using the canonical actual sphere distance, not the sphere chord metric. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold InnerProductGeometry
open scoped Bundle ContDiff Manifold NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

def roundDistance {m : ℕ} (x y : Compact.HopfSphere m) : ℝ :=
  @dist (Compact.HopfSphere m) (roundPathMetricSpace m).toDist x y

theorem roundDistance_eq_angle {m : ℕ} (x y : Compact.HopfSphere m) :
    roundDistance x y = angle (x : Compact.HopfAmbient m) (y : Compact.HopfAmbient m) := by
  have hdiag (z : Compact.HopfSphere m) (v : TangentSpace (𝓡 (2*m+1)) z) :
      (roundMetric m).inner z v v = ‖v‖^2 := by
    rw [roundMetric,ContMDiffRiemannianMetric.ofLE_inner,TauCeti.sphereRoundMetric_inner,
      ← TauCeti.inner_tangentSpace_sphere,real_inner_self_eq_norm_sq]
  have hcopy := TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul
    (g := roundMetric m) (C := 1) one_ne_zero
    (fun z v => by simpa only [NNReal.coe_one,one_pow,one_mul] using hdiag z v) x y
  rw [ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq] at hcopy
  simp only [ENNReal.coe_one,one_mul] at hcopy
  have he : @edist (Compact.HopfSphere m) (roundPathMetricSpace m).toEDist x y =
      ENNReal.ofReal (angle (x : Compact.HopfAmbient m) (y : Compact.HopfAmbient m)) := by
    calc
      _ = MetricScaling.intrinsicEDist (roundMetric m) x y := rfl
      _ = _root_.Manifold.riemannianEDist (𝓡 (2*m+1)) x y := hcopy
      _ = _ := TauCeti.riemannianEDist_sphere (show 2*m+1 ≠ 0 by omega) x y
  have hr := congrArg ENNReal.toReal he
  rw [← @dist_edist (Compact.HopfSphere m) (roundPathMetricSpace m).toPseudoMetricSpace x y,
    ENNReal.toReal_ofReal (angle_nonneg _ _)] at hr
  exact hr

theorem roundDistance_le_chord {m : ℕ} (x y : Compact.HopfSphere m) :
    roundDistance x y ≤ (Real.pi/2)*‖(x : Compact.HopfAmbient m)-(y : Compact.HopfAmbient m)‖ := by
  rw [roundDistance_eq_angle]
  exact unit_angle_le_pi_half_chord _ _
    (by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
    (by simpa only [Metric.mem_sphere,dist_zero_right] using y.property)

theorem compactDistance_prod_sq_le {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) :
    (compactDistance hS x y)^2 ≤ (poleDistance hS x.1 y.1)^2+(roundDistance x.2 y.2)^2 := by
  letI : MetricSpace (PoleSphere p) := polePathMetricSpace p S hS
  letI : PseudoMetricSpace (PoleSphere p) := (polePathMetricSpace p S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (PoleSphere p) := (polePathMetricSpace p S hS).toPseudoEMetricSpace
  letI : UniformSpace (PoleSphere p) := (polePathMetricSpace p S hS).toUniformSpace
  letI : CompleteSpace (PoleSphere p) := polePathMetricSpace_complete p S hS
  letI : MetricSpace (Compact.HopfSphere m) := roundPathMetricSpace m
  letI : PseudoMetricSpace (Compact.HopfSphere m) := (roundPathMetricSpace m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Compact.HopfSphere m) := (roundPathMetricSpace m).toPseudoEMetricSpace
  letI : UniformSpace (Compact.HopfSphere m) := (roundPathMetricSpace m).toUniformSpace
  letI : CompleteSpace (Compact.HopfSphere m) := roundPathMetricSpace_complete m
  have hd := Geometry.intrinsicEDist_prod_le_l2 (poleMetric p S hS) (roundMetric m)
    (polePathMetricSpace_isRiemannian p S hS) (roundPathMetricSpace_isRiemannian m) x.1 y.1 x.2 y.2
  change MetricScaling.intrinsicEDist (riemannianMetric p m S hS) x y ≤ _ at hd
  have he : @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist x y ≤
      ENNReal.ofReal (Real.sqrt ((poleDistance hS x.1 y.1)^2+(roundDistance x.2 y.2)^2)) := by
    exact hd
  have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) he
  rw [← @dist_edist (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace x y,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr
  have hs := (sq_le_sq₀ (show 0 ≤ compactDistance hS x y from
      @dist_nonneg _ (pathMetricSpace p m S hS).toPseudoMetricSpace _ _) (Real.sqrt_nonneg _)).mpr hr
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  exact hs

end
end RicciVerification.Comparison
