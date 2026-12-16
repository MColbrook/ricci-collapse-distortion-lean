module

public import RicciVerification.BlowdownPositiveProjection
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-! The genuine positive radial base path distance equals the ambient
restriction of the full p=0 source metric. The nontrivial inequality is
proved by the smooth length-decreasing positive projections and their
actual limit. It is not assumed from the local Riemannian isometry. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem positiveBase_edist_eq {m : ℕ} (a b : Cartesian.WarpedBase m) :
    letI := Cartesian.warpedBaseRiemannianBundle m
    @edist (Cartesian.WarpedBase m) (positiveBaseMetric m).toEDist a b=
      Manifold.riemannianEDist (Cartesian.warpedBaseModel m) a b := rfl

 theorem positiveBase_inclusion_dist_le {m : ℕ} (a b : Cartesian.WarpedBase m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (Cartesian.warpedBaseToReduced a) (Cartesian.warpedBaseToReduced b)≤
      @dist (Cartesian.WarpedBase m) (positiveBaseMetric m).toDist a b := by
  letI := Cartesian.warpedBaseRiemannianBundle m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  have he := (Cartesian.warpedBaseToReduced_isLocalRiemannianIsometry m).riemannianEDist_le a b
  rw [←positiveBase_edist_eq,←Cartesian.cartesianMetricSpace_edist_eq] at he
  rw [@edist_dist (Cartesian.WarpedBase m) (positiveBaseMetric m).toPseudoMetricSpace a b,
    @edist_dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
      (Cartesian.warpedBaseToReduced a) (Cartesian.warpedBaseToReduced b)] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (@dist_nonneg (Cartesian.WarpedBase m) (positiveBaseMetric m).toPseudoMetricSpace a b)).mp he

 /-- Positive points approximating the identity, defined at every real parameter. -/
 def approxBase {m : ℕ} (a : Cartesian.WarpedBase m) (ε : ℝ) : Cartesian.WarpedBase m :=
    (⟨Real.sqrt (ε^2+(a.1 : ℝ)^2),Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg ε) (sq_pos_of_pos a.1.property))⟩,a.2)

 theorem approxBase_continuous {m : ℕ} (a : Cartesian.WarpedBase m) : Continuous (approxBase a) := by
  unfold approxBase
  exact ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).subtype_mk
    (fun ε => Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg ε) (sq_pos_of_pos a.1.property)))).prodMk continuous_const

 theorem approxBase_zero {m : ℕ} (a : Cartesian.WarpedBase m) : approxBase a 0=a := by
  apply Prod.ext
  · apply Subtype.ext
    change Real.sqrt ((0:ℝ)^2+(a.1 : ℝ)^2)=(a.1 : ℝ)
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq a.1.property.le]
  · rfl

 theorem approxBase_tendsto {m : ℕ} (a : Cartesian.WarpedBase m) :
    Tendsto (approxBase a) (𝓝 (0:ℝ)) (𝓝 a) := by
  simpa only [approxBase_zero] using (approxBase_continuous a).tendsto (0:ℝ)

 theorem approxBase_eq_regularized {m : ℕ} (a : Cartesian.WarpedBase m) {ε : ℝ} (hε : 0 < ε) :
    approxBase a ε=regularizedBaseMap (ε^2) (sq_pos_of_pos hε) (Cartesian.warpedBaseToReduced a) := by
  apply Prod.ext
  · apply Subtype.ext
    change Real.sqrt (ε^2+(a.1 : ℝ)^2)=
      Real.sqrt (ε^2+Cartesian.radiusSquared (Cartesian.warpedBaseToReduced a))
    rw [Reduced.radiusSquared_eq]
    rfl
  · rfl

 theorem positiveBase_dist_le_reduced {m : ℕ} (a b : Cartesian.WarpedBase m) :
    @dist (Cartesian.WarpedBase m) (positiveBaseMetric m).toDist a b≤
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (Cartesian.warpedBaseToReduced a) (Cartesian.warpedBaseToReduced b) := by
  letI : MetricSpace (Cartesian.WarpedBase m) := positiveBaseMetric m
  letI : PseudoMetricSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toPseudoMetricSpace
  letI : UniformSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toUniformSpace
  letI : Dist (Cartesian.WarpedBase m) := (positiveBaseMetric m).toDist
  have ht := ((approxBase_tendsto a).mono_left nhdsWithin_le_nhds).dist
    ((approxBase_tendsto b).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  apply le_of_tendsto ht
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0 < ε from self_mem_nhdsWithin] with ε hε
  rw [approxBase_eq_regularized a hε,approxBase_eq_regularized b hε]
  exact regularizedBaseMap_dist_le (sq_pos_of_pos hε)
    (Cartesian.warpedBaseToReduced a) (Cartesian.warpedBaseToReduced b)

 /-- Actual positive-base path distances, with arbitrary ambient excursions allowed. -/
 theorem positiveBase_dist_eq {m : ℕ} (a b : Cartesian.WarpedBase m) :
    @dist (Cartesian.WarpedBase m) (positiveBaseMetric m).toDist a b=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (Cartesian.warpedBaseToReduced a) (Cartesian.warpedBaseToReduced b) :=
    le_antisymm (positiveBase_dist_le_reduced a b) (positiveBase_inclusion_dist_le a b)

 theorem positiveBase_inclusion_isometry (m : ℕ) :
    @Isometry (Cartesian.WarpedBase m) (Reduced.Space m)
      (positiveBaseMetric m).toPseudoEMetricSpace (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
      (@Cartesian.warpedBaseToReduced m) := by
  letI : MetricSpace (Cartesian.WarpedBase m) := positiveBaseMetric m
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toPseudoMetricSpace
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro a b
  exact (positiveBase_dist_eq a b).symm

#print axioms positiveBase_inclusion_dist_le
#print axioms positiveBase_dist_le_reduced
#print axioms positiveBase_dist_eq
#print axioms positiveBase_inclusion_isometry

end
end RicciVerification.Blowdown
