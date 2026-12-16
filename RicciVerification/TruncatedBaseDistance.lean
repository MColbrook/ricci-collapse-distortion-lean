module

public import RicciVerification.TruncatedBaseGeometry
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Equality of the genuine positive truncated-base intrinsic distance
with the full source ambient restriction. The hard inequality is proved
by smooth, globally length-decreasing maps into the truncated domain
that approach both positive endpoints. No global intrinsic-distance
conclusion is inferred solely from local Riemannian isometry. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem truncatedMetricSpace_edist_eq {δ : ℝ} {m : ℕ} (a b : TruncatedBase δ m) :
    letI := truncatedBundle δ m
    @edist (TruncatedBase δ m) (truncatedMetricSpace δ m).toEDist a b=
      Manifold.riemannianEDist 𝓘(ℝ,Reduced.Space m) a b := rfl

 theorem truncated_inclusion_dist_le {δ : ℝ} {m : ℕ} (a b : TruncatedBase δ m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist a.val b.val≤
      @dist (TruncatedBase δ m) (truncatedMetricSpace δ m).toDist a b := by
  letI := truncatedBundle δ m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  have he := (truncated_inclusion_isLocalRiemannianIsometry δ m).riemannianEDist_le a b
  rw [←truncatedMetricSpace_edist_eq,←Cartesian.cartesianMetricSpace_edist_eq] at he
  rw [@edist_dist (TruncatedBase δ m) (truncatedMetricSpace δ m).toPseudoMetricSpace a b,
    @edist_dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace a.val b.val] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (@dist_nonneg (TruncatedBase δ m) (truncatedMetricSpace δ m).toPseudoMetricSpace a b)).mp he

 def truncatedApprox {δ : ℝ} {m : ℕ} (hδ : 0 < δ) (a : TruncatedBase δ m) (n : ℕ) :
    TruncatedBase δ m := softTruncatedMap (by positivity : 0 < 1/((n : ℝ)+1)) hδ a.val

 theorem truncatedApprox_tendsto {δ : ℝ} {m : ℕ} (hδ : 0 < δ) (a : TruncatedBase δ m) :
    Tendsto (truncatedApprox hδ a) atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  have h := (softRadialClamp_tendsto hδ.le a.val).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n : ℕ => softRadialClamp (1/((n : ℝ)+1)) δ a.val) atTop (𝓝 a.val)
  simpa only [Function.comp_def,radialClamp_fix hδ a.val a.property.le] using h

 theorem truncated_dist_le_ambient {δ : ℝ} {m : ℕ} (hδ : 0 < δ) (a b : TruncatedBase δ m) :
    @dist (TruncatedBase δ m) (truncatedMetricSpace δ m).toDist a b≤
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist a.val b.val := by
  letI : MetricSpace (TruncatedBase δ m) := truncatedMetricSpace δ m
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toPseudoMetricSpace
  letI : UniformSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toUniformSpace
  letI : Dist (TruncatedBase δ m) := (truncatedMetricSpace δ m).toDist
  have ht := (truncatedApprox_tendsto hδ a).dist (truncatedApprox_tendsto hδ b)
  apply le_of_tendsto ht
  exact Eventually.of_forall (fun n => softTruncatedMap_dist_le
    (by positivity : 0 < 1/((n : ℝ)+1)) hδ a.val b.val)

/-- Genuine intrinsic distances agree even when ambient paths may cross the truncation boundary. -/
 theorem truncated_dist_eq {δ : ℝ} {m : ℕ} (hδ : 0 < δ) (a b : TruncatedBase δ m) :
    @dist (TruncatedBase δ m) (truncatedMetricSpace δ m).toDist a b=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist a.val b.val :=
    le_antisymm (truncated_dist_le_ambient hδ a b) (truncated_inclusion_dist_le a b)

 theorem truncated_inclusion_isometry {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    @Isometry (TruncatedBase δ m) (Reduced.Space m)
      (truncatedMetricSpace δ m).toPseudoEMetricSpace (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
      Subtype.val := by
  letI : MetricSpace (TruncatedBase δ m) := truncatedMetricSpace δ m
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toPseudoMetricSpace
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro a b
  exact (truncated_dist_eq hδ a b).symm

#print axioms truncated_inclusion_dist_le
#print axioms truncatedApprox_tendsto
#print axioms truncated_dist_le_ambient
#print axioms truncated_dist_eq
#print axioms truncated_inclusion_isometry

end
end RicciVerification.Blowdown