module

public import RicciVerification.CompactVolumeLower
public import RicciVerification.MetricBallVolume
import Mathlib.Tactic.Linarith

/-! Actual unit-ball volumes for the diameter-normalized source metric.
The measure is its canonical Riemannian volume and every displayed ball
uses the same genuine normalized path metric. Complete geodesic spheres
are null, so each unit ball has the total volume. Combined with the
proved global tensor and diameter bounds this supplies the uniform
b(pm)S^(-d) lower bound at every center, without an unproved comparison
or a pointed-volume hypothesis. This is the volume ingredient only;
the finite closed distortion transfer is a separate obligation. -/
@[expose] public section
open Bundle TauCeti.Manifold MeasureTheory
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension compactManifoldNonempty

 def normalizedUnitBallVolume (p m : ℕ) (S : ℝ) (hS : 0 < S) (o : Manifold p m) : ℝ :=
    letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
      ⟨(normalizedRiemannianMetric p m S hS).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
        (fun q : Manifold p m => TangentSpace (model p m) q) :=
      Bundle.instIsContinuousRiemannianBundle (normalizedRiemannianMetric p m S hS).toContinuousRiemannianMetric
    (TauCeti.riemannianVolume (model p m) (Manifold p m)).real
      (@Metric.ball (Manifold p m) (normalizedMetricSpace p m S hS).toPseudoMetricSpace o 1)

 theorem normalizedUnitBallVolume_eq_total (p m : ℕ) (S : ℝ) (hS : 0 < S)
    (o : Manifold p m) :
    normalizedUnitBallVolume p m S hS o =
      Geometry.metricVolume (normalizedRiemannianMetric p m S hS) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    ⟨(normalizedRiemannianMetric p m S hS).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (model p m) ∞
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
    Bundle.instIsContMDiffRiemannianBundle (normalizedRiemannianMetric p m S hS)
  letI : IsContinuousRiemannianBundle
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
    Bundle.instIsContinuousRiemannianBundle (normalizedRiemannianMetric p m S hS).toContinuousRiemannianMetric
  letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toPseudoEMetricSpace
  letI : UniformSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toUniformSpace
  letI : Dist (Manifold p m) := (normalizedMetricSpace p m S hS).toDist
  letI : EDist (Manifold p m) := (normalizedMetricSpace p m S hS).toEDist
  letI : CompleteSpace (Manifold p m) := normalizedMetricSpace_complete p m S hS
  letI : IsRiemannianManifold (model p m) (Manifold p m) :=
    normalizedMetricSpace_isRiemannian p m S hS
  have hbound : ∀ x : Manifold p m, dist x o ≤ 1 := by
    intro x
    have hb := Metric.dist_le_diam_of_mem (s := (Set.univ : Set (Manifold p m)))
      isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ o)
    simpa only [normalizedMetricSpace_diam p m S hS] using hb
  have hv := Geometry.riemannianVolume_ball_real_eq_total (I := model p m)
    o (by norm_num : (0:ℝ) < 1) hbound
  change (TauCeti.riemannianVolume (model p m) (Manifold p m)).real (Metric.ball o 1) = _
  rw [Geometry.metricVolume_eq_base]
  exact hv

/-- The same positive constant works before choosing S or the center. -/
 theorem normalizedUnitBallVolume_lower {p m : ℕ} {S : ℝ} (hS : 16 ≤ S)
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) (o : Manifold p m) :
    volumeLowerConstant p m/S^(p+2*m+2) ≤
      normalizedUnitBallVolume p m S (by linarith) o := by
  rw [normalizedUnitBallVolume_eq_total]
  exact normalizedRiemannianMetric_volume_lower hS hp hm

#print axioms normalizedUnitBallVolume_eq_total
#print axioms normalizedUnitBallVolume_lower

end
end RicciVerification.Compact
