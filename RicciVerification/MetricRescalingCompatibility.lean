module

public import RicciVerification.MetricRescale
public import RicciVerification.MetricRescaling

/-! Compatibility of the actual rescaled smooth Riemannian metric with
its topology-preserving diameter-divided ordinary metric. This is a genuine
IsRiemannianManifold witness, not only a real-valued distance formula. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace RicciVerification.MetricScaling
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Dividing the actual ordinary path metric by D agrees with rescaling
its supplied smooth Riemannian metric by D⁻². The new ordinary metric
retains the original topology definitionally by Geometry.dividedMetric. -/
theorem dividedMetric_isRiemannian
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hdist : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      IsRiemannianManifold I M) {D : ℝ} (hD : 0 < D) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(rescale g ((D⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hD))).toRiemannianMetric⟩
    letI : PseudoEMetricSpace M :=
      (Geometry.dividedMetric (inferInstance : MetricSpace M) D hD).toPseudoEMetricSpace
    IsRiemannianManifold I M := by
  let d : MetricSpace M := inferInstance
  have hold (x y : M) : intrinsicEDist g x y = ENNReal.ofReal (@dist M d.toDist x y) := by
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsRiemannianManifold I M := hdist
    exact (IsRiemannianManifold.out x y).symm.trans (edist_dist x y)
  letI : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(rescale g ((D⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hD))).toRiemannianMetric⟩
  letI : PseudoEMetricSpace M := (Geometry.dividedMetric d D hD).toPseudoEMetricSpace
  refine ⟨fun x y => ?_⟩
  change @edist M (Geometry.dividedMetric d D hD).toEDist x y =
    intrinsicEDist (rescale g ((D⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hD))) x y
  rw [intrinsicEDist_rescale_sq g (inv_pos.mpr hD), hold]
  rw [@edist_dist M (Geometry.dividedMetric d D hD).toPseudoMetricSpace,
    Geometry.dividedMetric_dist, div_eq_mul_inv, mul_comm,
    ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]

end
end RicciVerification.MetricScaling
