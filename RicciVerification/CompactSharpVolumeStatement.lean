module

public import RicciVerification.CompactSharpVolume
public import RicciVerification.CompactSubmissionStatement

/-! Sharp volume bounds for every presentation of the supplied tensor and
its actual diameter normalization. The elementary structure-extensionality
arguments reuse the proofs in ComparisonSubmissionStatement and
MetricUniqueness (this project); genuine volume and rescaling suppliers
retain their pinned Tau Ceti/Mathlib attribution. No volume conclusion is
assumed. Constants are fixed before the scale and every supplied metric. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
namespace RicciVerification.CompactSubmission
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem smoothMetric_eq_of_inner_eq {p m : ℕ} (g g' : SmoothMetric p m)
    (h : g.inner=g'.inner) : g=g' := by
  cases g
  cases g'
  cases h
  rfl

 theorem metricSpace_eq_of_dist_eq {M : Type*} (d d' : MetricSpace M)
    (h : ∀x y,@dist M d.toDist x y=@dist M d'.toDist x y) : d=d' := by
  apply MetricSpace.ext
  exact congrArg (@Dist.mk M) (funext fun x => funext fun y => h x y)

 theorem isPaperMetric_unique {p m : ℕ} {S : ℝ} (hS : 0<S)
    (g : SmoothMetric p m) (d : MetricSpace (Space p m)) (hg : IsPaperMetric S g d) :
    g=Compact.riemannianMetric p m S hS ∧ d=Compact.pathMetricSpace p m S hS := by
  have ha := actual_isPaperMetric p m hS
  have he : g=Compact.riemannianMetric p m S hS := by
    apply smoothMetric_eq_of_inner_eq
    funext q
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (hg.1 q u v).trans (ha.1 q u v).symm
  refine ⟨he,?_⟩
  subst g
  apply metricSpace_eq_of_dist_eq
  intro x y
  have h := congrArg ENNReal.toReal ((hg.2.1 x y).trans (ha.2.1 x y).symm)
  rw [@edist_dist (Space p m) d.toPseudoMetricSpace,
    @edist_dist (Space p m) (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace] at h
  simpa only [ENNReal.toReal_ofReal (@dist_nonneg (Space p m) d.toPseudoMetricSpace x y),
    ENNReal.toReal_ofReal (@dist_nonneg (Space p m)
      (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace x y)] using h

 theorem isDiameterNormalization_unique {p m : ℕ} {S : ℝ} (hS : 0<S)
    (g gHat : SmoothMetric p m) (d dHat : MetricSpace (Space p m))
    (hg : IsPaperMetric S g d) (hn : IsDiameterNormalization g gHat d dHat) :
    gHat=Compact.normalizedRiemannianMetric p m S hS ∧
      dHat=Compact.normalizedMetricSpace p m S hS := by
  obtain ⟨rfl,rfl⟩ := isPaperMetric_unique hS g d hg
  have ha := actual_isDiameterNormalization p m hS
  constructor
  · apply smoothMetric_eq_of_inner_eq
    funext q
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (hn.2.1 q u v).trans (ha.2.1 q u v).symm
  · apply metricSpace_eq_of_dist_eq
    intro x y
    exact (hn.2.2 x y).trans (ha.2.2 x y).symm

 theorem totalVolume_sharp {p m : ℕ} {S : ℝ} (hS : 1≤S)
    (g : SmoothMetric p m) (d : MetricSpace (Space p m)) (hg : IsPaperMetric S g d) :
    totalVolume g ≤ Compact.sharpVolumeConstant p m*S^(((p : ℝ)+m+3)/2) := by
  obtain ⟨rfl,_⟩ := isPaperMetric_unique (by linarith : 0<S) g d hg
  exact Compact.compact_volume_sharp hS

 theorem normalized_totalVolume_sharp {p m : ℕ} {S : ℝ} (hS : 1≤S)
    (g gHat : SmoothMetric p m) (d dHat : MetricSpace (Space p m))
    (hg : IsPaperMetric S g d) (hn : IsDiameterNormalization g gHat d dHat) :
    totalVolume gHat ≤ Compact.sharpNormalizedVolumeConstant p m*S^(-((p : ℝ)+3*m+1)/2) := by
  obtain ⟨rfl,_⟩ := isDiameterNormalization_unique (by linarith : 0<S) g gHat d dHat hg hn
  exact Compact.normalized_volume_sharp hS

/-- Positive dimension-dependent constants precede all scales and all exact
source/normalized metric presentations. Existence accompanies the universal
conclusion, so no realization or volume bound is an additional premise. -/
 theorem source_sharp_volume_bounds (p m : ℕ) :
    ∃ Cr Cn : ℝ,0<Cr ∧ 0<Cn ∧ ∀S : ℝ,1≤S →
      (∃(g : SmoothMetric p m)(d : MetricSpace (Space p m))
        (gHat : SmoothMetric p m)(dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d ∧ IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat) ∧
      (∀(g : SmoothMetric p m)(d : MetricSpace (Space p m)),IsPaperMetric S g d →
        totalVolume g≤Cr*S^(((p : ℝ)+m+3)/2)) ∧
      (∀(g gHat : SmoothMetric p m)(d dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d → IsDiameterNormalization g gHat d dHat →
        totalVolume gHat≤Cn*S^(-((p : ℝ)+3*m+1)/2)) := by
  refine ⟨1+Compact.sharpVolumeConstant p m,1+Compact.sharpNormalizedVolumeConstant p m,
    by linarith [Compact.sharpVolumeConstant_nonneg p m],
    by linarith [Compact.sharpNormalizedVolumeConstant_nonneg p m],?_⟩
  intro S hS
  have hs : 0<S := by linarith
  refine ⟨⟨Compact.riemannianMetric p m S hs,Compact.pathMetricSpace p m S hs,
    Compact.normalizedRiemannianMetric p m S hs,Compact.normalizedMetricSpace p m S hs,
    actual_isPaperMetric p m hs,normalized_isPathMetric p m hs,
    actual_isDiameterNormalization p m hs⟩,?_,?_⟩
  · intro g d hg
    exact (totalVolume_sharp hS g d hg).trans
      (mul_le_mul_of_nonneg_right (by linarith : Compact.sharpVolumeConstant p m≤1+Compact.sharpVolumeConstant p m)
        (Real.rpow_nonneg hs.le _))
  · intro g gHat d dHat hg hn
    exact (normalized_totalVolume_sharp hS g gHat d dHat hg hn).trans
      (mul_le_mul_of_nonneg_right (by linarith : Compact.sharpNormalizedVolumeConstant p m≤1+Compact.sharpNormalizedVolumeConstant p m)
        (Real.rpow_nonneg hs.le _))

end
end RicciVerification.CompactSubmission

#print axioms RicciVerification.CompactSubmission.smoothMetric_eq_of_inner_eq
#print axioms RicciVerification.CompactSubmission.metricSpace_eq_of_dist_eq
#print axioms RicciVerification.CompactSubmission.isPaperMetric_unique
#print axioms RicciVerification.CompactSubmission.isDiameterNormalization_unique
#print axioms RicciVerification.CompactSubmission.totalVolume_sharp
#print axioms RicciVerification.CompactSubmission.normalized_totalVolume_sharp
#print axioms RicciVerification.CompactSubmission.source_sharp_volume_bounds
