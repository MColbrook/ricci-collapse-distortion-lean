module

public import RicciVerification.ComparisonSubmissionDefinitions
public import RicciVerification.ComparisonNormalized
public import RicciVerification.ComparisonEmbedding
public import RicciVerification.ComparisonGHLower
public import RicciVerification.CompactSubmissionStatement
import Mathlib.Tactic.Linarith

/-! Full Proposition 5.2, preserving the exact k_S and g_S tensors and
actual diameter-normalized path metrics. Existence accompanies universal
conclusions for every realization of the source metrics. Both GH rates,
actual sectional/Ricci curvature and the literal R^(d+2) embedding are
proved, including both poles. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000
namespace RicciVerification.ComparisonSubmission
noncomputable section
attribute [local instance] poleDimension hopfDimension spaceNonempty intervalNonempty

private theorem smoothMetric_eq {p m : ℕ} (g g' : SmoothMetric p m) (h : g.inner = g'.inner) : g = g' := by
  cases g
  cases g'
  cases h
  rfl

private theorem metricSpace_eq {M : Type*} (d d' : MetricSpace M)
    (h : ∀ x y, @edist M d.toEDist x y = @edist M d'.toEDist x y) : d = d' := by
  have hd : ∀ x y, @dist M d.toDist x y = @dist M d'.toDist x y := by
    intro x y
    have he := congrArg ENNReal.toReal (h x y)
    rw [@edist_dist M d.toPseudoMetricSpace,@edist_dist M d'.toPseudoMetricSpace] at he
    simpa only [ENNReal.toReal_ofReal (@dist_nonneg M d.toPseudoMetricSpace x y),
      ENNReal.toReal_ofReal (@dist_nonneg M d'.toPseudoMetricSpace x y)] using he
  apply MetricSpace.ext
  exact congrArg (@Dist.mk M) (funext fun x => funext fun y => hd x y)

theorem actual_isPaperMetric (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsPaperMetric S (Comparison.riemannianMetric p m S hS) (Comparison.pathMetricSpace p m S hS) := by
  refine ⟨?_,Comparison.pathMetricSpace_edist_eq p m S hS,
    Comparison.pathMetricSpace_topology p m S hS,Comparison.pathMetricSpace_complete p m S hS⟩
  intro q u v
  rw [Comparison.riemannianMetric_inner,Comparison.tensor_apply]
  rfl

theorem isPaperMetric_unique {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (g : SmoothMetric p m) (d : MetricSpace (Space p m)) (hg : IsPaperMetric S g d) :
    g = Comparison.riemannianMetric p m S hS ∧ d = Comparison.pathMetricSpace p m S hS := by
  have ha := actual_isPaperMetric p m hS
  have he : g = Comparison.riemannianMetric p m S hS := by
    apply smoothMetric_eq
    funext q
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (hg.1 q u v).trans (ha.1 q u v).symm
  refine ⟨he,?_⟩
  subst g
  exact metricSpace_eq d (Comparison.pathMetricSpace p m S hS)
    (fun x y => (hg.2.1 x y).trans (ha.2.1 x y).symm)

private theorem compact_isPaperMetric_unique {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m))
    (hg : CompactSubmission.IsPaperMetric S g d) :
    g = Compact.riemannianMetric p m S hS ∧ d = Compact.pathMetricSpace p m S hS := by
  have ha := CompactSubmission.actual_isPaperMetric p m hS
  have he : g = Compact.riemannianMetric p m S hS := by
    apply smoothMetric_eq
    funext q
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (hg.1 q u v).trans (ha.1 q u v).symm
  refine ⟨he,?_⟩
  subst g
  exact metricSpace_eq d (Compact.pathMetricSpace p m S hS)
    (fun x y => (hg.2.1 x y).trans (ha.2.1 x y).symm)

theorem normalized_isPathMetric (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsPathMetric (Comparison.normalizedRiemannianMetric p m S hS)
      (Comparison.normalizedMetricSpace p m S hS) := by
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) :=
    ⟨(Comparison.normalizedRiemannianMetric p m S hS).toRiemannianMetric⟩
  letI : PseudoEMetricSpace (Space p m) := (Comparison.normalizedMetricSpace p m S hS).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Space p m) :=
    Comparison.normalizedRiemannianMetric_isRiemannian p m S hS
  exact ⟨fun x y => IsRiemannianManifold.out x y,
    Comparison.normalizedMetricSpace_topology p m S hS,Comparison.normalizedMetricSpace_complete p m S hS⟩

theorem actual_isDiameterNormalization (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsDiameterNormalization (Comparison.riemannianMetric p m S hS)
      (Comparison.normalizedRiemannianMetric p m S hS)
      (Comparison.pathMetricSpace p m S hS) (Comparison.normalizedMetricSpace p m S hS) :=
  ⟨Comparison.compactDiameter_pos hS,Comparison.normalizedRiemannianMetric_inner hS,fun _ _ => rfl⟩

theorem normalized_hasEuclideanEmbedding {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S) :
    HasEuclideanEmbedding (Comparison.normalizedMetricSpace p m S hS) := by
  let D := Comparison.compactDiameter (p := p) (m := m) hS
  have hD : 0 < D := Comparison.compactDiameter_pos hS
  let f := @Comparison.normalizedEuclideanEmbedding p m S D
  have hb (x y : Space p m) :
      @dist (Space p m) (Comparison.normalizedMetricSpace p m S hS).toDist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 3 * @dist (Space p m) (Comparison.normalizedMetricSpace p m S hS).toDist x y := by
    rw [Comparison.normalizedMetricSpace_dist hS x y]
    exact Comparison.normalizedEuclideanEmbedding_bounds hp hS hD x y
  refine ⟨f,?_,hb⟩
  intro x y heq
  have h := (hb x y).1
  rw [heq,dist_self] at h
  exact @dist_eq_zero (Space p m) (Comparison.normalizedMetricSpace p m S hS) x y |>.mp
    (le_antisymm h (@dist_nonneg _ (Comparison.normalizedMetricSpace p m S hS).toPseudoMetricSpace x y))

theorem comparison_geometry {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    {S : ℝ} (hS : 16 ≤ S) (k : SmoothMetric p m) (d : MetricSpace (Space p m))
    (hk : IsPaperMetric S k d) :
    HasNonnegativeSectional k ∧ HasEuclideanEmbedding d ∧
    ∃ (kHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
      IsPathMetric kHat dHat ∧ IsDiameterNormalization k kHat d dHat ∧
      HasRicciLower kHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
      HasNonnegativeSectional kHat ∧ HasEuclideanEmbedding dHat ∧ HasSharpIntervalGHRate S dHat := by
  have hs : 0 < S := by linarith
  obtain ⟨rfl,rfl⟩ := isPaperMetric_unique hs k d hk
  refine ⟨?_,Comparison.euclidean_embedding_distortion_three (by omega) hs,
    Comparison.normalizedRiemannianMetric p m S hs,Comparison.normalizedMetricSpace p m S hs,
    normalized_isPathMetric p m hs,actual_isDiameterNormalization p m hs,
    Comparison.normalizedRiemannianMetric_ricci_lower (by linarith) (by omega) (by omega),
    Comparison.normalizedMetricSpace_diam p m S hs,?_,normalized_hasEuclideanEmbedding (by omega) hs,
    ⟨rfl,?_,?_⟩⟩
  · intro q u v
    exact Comparison.riemannianMetric_sectional_nonneg hs q u v
  · intro q u v
    exact Comparison.normalizedRiemannianMetric_sectional_nonneg hs q u v
  · exact Comparison.normalized_gh_lower (by omega) (by linarith)
  · exact Comparison.normalized_gh_upper (by omega) (by linarith)

theorem compact_source_GH {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    {S : ℝ} (hS : 16 ≤ S) (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m))
    (hg : CompactSubmission.IsPaperMetric S g d) :
    ∃ (gHat : CompactSubmission.SmoothMetric p m) (dHat : MetricSpace (Space p m)),
      CompactSubmission.IsPathMetric gHat dHat ∧
      CompactSubmission.IsDiameterNormalization g gHat d dHat ∧
      CompactSubmission.diameter dHat = 1 ∧ HasSharpIntervalGHRate S dHat := by
  have hs : 0 < S := by linarith
  obtain ⟨rfl,rfl⟩ := compact_isPaperMetric_unique hs g d hg
  refine ⟨Compact.normalizedRiemannianMetric p m S hs,Compact.normalizedMetricSpace p m S hs,
    CompactSubmission.normalized_isPathMetric p m hs,CompactSubmission.actual_isDiameterNormalization p m hs,
    Compact.normalizedMetricSpace_diam p m S hs,⟨rfl,?_,?_⟩⟩
  · exact Compact.normalized_gh_lower (by omega) (by linarith)
  · exact Compact.normalized_gh_upper (by omega) (by linarith)

/-- The complete original comparison proposition, uniformly for S≥16.
Each exact source metric exists, and the conclusions hold for every
smooth metric/path-distance presentation realizing its exact tensor. -/
theorem source_proposition_5_2 (p m : ℕ) (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ S : ℝ, 16 ≤ S →
      (∃ (k : SmoothMetric p m) (d : MetricSpace (Space p m)), IsPaperMetric S k d) ∧
      (∀ (k : SmoothMetric p m) (d : MetricSpace (Space p m)), IsPaperMetric S k d →
        HasNonnegativeSectional k ∧ HasEuclideanEmbedding d ∧
        ∃ (kHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
          IsPathMetric kHat dHat ∧ IsDiameterNormalization k kHat d dHat ∧
          HasRicciLower kHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
          HasNonnegativeSectional kHat ∧ HasEuclideanEmbedding dHat ∧ HasSharpIntervalGHRate S dHat) ∧
      (∃ (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m)),
        CompactSubmission.IsPaperMetric S g d) ∧
      (∀ (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m)),
        CompactSubmission.IsPaperMetric S g d →
        ∃ (gHat : CompactSubmission.SmoothMetric p m) (dHat : MetricSpace (Space p m)),
          CompactSubmission.IsPathMetric gHat dHat ∧
          CompactSubmission.IsDiameterNormalization g gHat d dHat ∧
          CompactSubmission.diameter dHat = 1 ∧ HasSharpIntervalGHRate S dHat) := by
  intro S hS
  have hs : 0 < S := by linarith
  exact ⟨⟨Comparison.riemannianMetric p m S hs,Comparison.pathMetricSpace p m S hs,actual_isPaperMetric p m hs⟩,
    fun k d hk => comparison_geometry hp hm hS k d hk,
    ⟨Compact.riemannianMetric p m S hs,Compact.pathMetricSpace p m S hs,CompactSubmission.actual_isPaperMetric p m hs⟩,
    fun g d hg => compact_source_GH hp hm hS g d hg⟩

end
end RicciVerification.ComparisonSubmission
