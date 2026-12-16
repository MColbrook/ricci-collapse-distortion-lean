module

public import RicciVerification.BlowdownLimitTruncation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual limiting intrinsic distance on every positive radial truncation.
The reverse inequality is proved using genuine smooth maps of norm at most
one into the truncation and actual endpoint convergence. A local isometry
alone is not used to assume a global intrinsic-distance identity. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem limitSoftTruncated_dist_le {m : ℕ} {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (x y : Cartesian.WarpedBase m) :
    @dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toDist
      (limitSoftTruncated hε hδ x) (limitSoftTruncated hε hδ y)≤
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist x y := by
  letI := limitBaseBundle m
  letI := truncatedLimitBundle δ m hδ
  letI : MetricSpace (Cartesian.WarpedBase m) := positiveLimitPathMetric m
  letI : MetricSpace (TruncatedBase δ m) := truncatedLimitMetricSpace δ m hδ
  letI : PseudoMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoMetricSpace
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoEMetricSpace
  letI : Dist (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toDist
  letI : Dist (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toDist
  letI : EDist (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toEDist
  letI : EDist (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toEDist
  letI : IsRiemannianManifold (Cartesian.warpedBaseModel m) (Cartesian.WarpedBase m) :=
    limitBase_pathMetric_isRiemannian m
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) :=
    truncatedLimitMetricSpace_isRiemannian δ m hδ
  have hL : LipschitzWith 1 (@limitSoftTruncated m ε δ hε hδ) := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (I := Cartesian.warpedBaseModel m) (J := 𝓘(ℝ,Reduced.Space m))
      ((limitSoftTruncated_contMDiff hε hδ).of_le (by simp)) one_ne_zero
    intro q v
    simpa only [NNReal.coe_one,one_mul] using limitSoftTruncated_native_bound hε hδ q v
  simpa only [NNReal.coe_one,one_mul] using hL.dist_le_mul x y

 theorem truncatedLimit_inclusion_dist_le {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a b : TruncatedBase δ m) :
    @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
      (truncatedToPositive hδ a) (truncatedToPositive hδ b)≤
      @dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toDist a b := by
  letI := limitBaseBundle m
  letI := truncatedLimitBundle δ m hδ
  have he := (truncatedToPositive_isLocalRiemannianIsometry hδ m).riemannianEDist_le a b
  change @edist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toEDist
    (truncatedToPositive hδ a) (truncatedToPositive hδ b)≤
      @edist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toEDist a b at he
  rw [@edist_dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace,
    @edist_dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff (@dist_nonneg (TruncatedBase δ m)
    (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace a b)).mp he

 def limitTruncatedApprox {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a : TruncatedBase δ m) (n : ℕ) :
    TruncatedBase δ m := limitSoftTruncated (by positivity : 0<1/((n : ℝ)+1)) hδ (truncatedToPositive hδ a)

 theorem limitTruncatedApprox_tendsto {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a : TruncatedBase δ m) :
    Tendsto (limitTruncatedApprox hδ a) atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  have h := (softRadialClamp_tendsto hδ.le a.val).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n : ℕ => softRadialClamp (1/((n : ℝ)+1)) δ
    (Cartesian.warpedBaseToReduced (truncatedToPositive hδ a))) atTop (𝓝 a.val)
  rw [show Cartesian.warpedBaseToReduced (truncatedToPositive hδ a)=a.val from
    congrFun (truncatedToPositive_comp hδ m) a]
  simpa only [Function.comp_def,radialClamp_fix hδ a.val a.property.le] using h

 theorem truncatedLimit_dist_le_ambient {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a b : TruncatedBase δ m) :
    @dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toDist a b≤
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
        (truncatedToPositive hδ a) (truncatedToPositive hδ b) := by
  letI : MetricSpace (TruncatedBase δ m) := truncatedLimitMetricSpace δ m hδ
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace
  letI : UniformSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toUniformSpace
  letI : Dist (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toDist
  have ht := (limitTruncatedApprox_tendsto hδ a).dist (limitTruncatedApprox_tendsto hδ b)
  apply le_of_tendsto ht
  exact Eventually.of_forall (fun n => limitSoftTruncated_dist_le
    (by positivity : 0<1/((n : ℝ)+1)) hδ (truncatedToPositive hδ a) (truncatedToPositive hδ b))

 theorem truncatedLimit_dist_eq {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a b : TruncatedBase δ m) :
    @dist (TruncatedBase δ m) (truncatedLimitMetricSpace δ m hδ).toDist a b=
      @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist
        (truncatedToPositive hδ a) (truncatedToPositive hδ b) :=
    le_antisymm (truncatedLimit_dist_le_ambient hδ a b) (truncatedLimit_inclusion_dist_le hδ a b)

 theorem truncatedLimit_inclusion_isometry {δ : ℝ} (hδ : 0<δ) (m : ℕ) :
    @Isometry (TruncatedBase δ m) (Cartesian.WarpedBase m)
      (truncatedLimitMetricSpace δ m hδ).toPseudoEMetricSpace (positiveLimitPathMetric m).toPseudoEMetricSpace
      (truncatedToPositive hδ) := by
  letI : MetricSpace (TruncatedBase δ m) := truncatedLimitMetricSpace δ m hδ
  letI : MetricSpace (Cartesian.WarpedBase m) := positiveLimitPathMetric m
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoMetricSpace
  letI : PseudoMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro a b
  exact (truncatedLimit_dist_eq hδ a b).symm

#print axioms limitSoftTruncated_dist_le
#print axioms truncatedLimit_inclusion_dist_le
#print axioms limitTruncatedApprox_tendsto
#print axioms truncatedLimit_dist_le_ambient
#print axioms truncatedLimit_dist_eq
#print axioms truncatedLimit_inclusion_isometry

end
end RicciVerification.Blowdown
