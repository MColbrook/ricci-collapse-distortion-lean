module

public import RicciVerification.BlowdownFullMaps
public import RicciVerification.MetricRescalingCompatibility

/-! The actual smooth metric associated with the named full source
blowdown distance d_g/R. The original topology and exact Riemannian
path-distance compatibility are retained; no metric comparison is assumed. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 def fullRescaledRiemannianMetric (p m : ℕ) {R : ℝ} (hR : 0<R) :=
    MetricScaling.rescale (Cartesian.riemannianMetric p m) (R⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hR))

 @[instance_reducible] def fullRescaledRiemannianBundle (p m : ℕ) {R : ℝ} (hR : 0<R) :
    RiemannianBundle (TangentSpace 𝓘(ℝ,Cartesian.Space p m) : Cartesian.Space p m → Type _) :=
    ⟨(fullRescaledRiemannianMetric p m hR).toRiemannianMetric⟩

 theorem fullRescaledRiemannianMetric_inner {p m : ℕ} {R : ℝ} (hR : 0<R) (q : Cartesian.Space p m)
    (v w : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q) :
    (fullRescaledRiemannianMetric p m hR).inner q v w=R⁻¹^2*Cartesian.metricTensor q
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) (NormedSpace.fromTangentSpace (𝕜 := ℝ) q w) := by
  rw [fullRescaledRiemannianMetric,MetricScaling.rescale_inner,Cartesian.riemannianMetric_inner]
  rfl

 theorem fullRescaledMetricSpace_isRiemannian (p m : ℕ) {R : ℝ} (hR : 0<R) :
    letI := fullRescaledRiemannianBundle p m hR
    letI : PseudoEMetricSpace (Cartesian.Space p m) := (fullRescaledMetricSpace p m hR).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) := by
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  exact MetricScaling.dividedMetric_isRiemannian (Cartesian.riemannianMetric p m)
    (Cartesian.cartesianMetricSpace_isRiemannian p m) hR

#print axioms fullRescaledRiemannianMetric_inner
#print axioms fullRescaledMetricSpace_isRiemannian
end
end RicciVerification.Blowdown