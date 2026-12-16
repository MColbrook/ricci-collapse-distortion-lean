module

public import RicciVerification.Completeness

/-! The exact tensor and genuine path-distance condition determine both
the smooth metric and its distance. -/

@[expose] public section

open scoped ContDiff Manifold
open Bundle
namespace RicciVerification.Cartesian
noncomputable section

theorem smoothMetric_eq_of_inner_eq {p m : ℕ}
    (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q))
    (h : g.inner = g'.inner) : g = g' := by
  cases g
  cases g'
  cases h
  rfl

theorem isPaperMetric_unique {p m : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q))
    (d : MetricSpace (Space p m)) (h : IsPaperMetric p m g d) :
    g = riemannianMetric p m ∧ d = cartesianMetricSpace p m := by
  have hg : g = riemannianMetric p m := by
    apply smoothMetric_eq_of_inner_eq
    funext q
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact (h.1 q v w).trans (riemannianMetric_inner p m q v w).symm
  refine ⟨hg, ?_⟩
  subst g
  have hed : ∀ x y : Space p m, @edist (Space p m) d.toEDist x y =
      @edist (Space p m) (cartesianMetricSpace p m).toEDist x y := by
    intro x y
    exact h.2.1 x y
  have hdist : ∀ x y : Space p m, @dist (Space p m) d.toDist x y =
      @dist (Space p m) (cartesianMetricSpace p m).toDist x y := by
    intro x y
    have he := congrArg ENNReal.toReal (hed x y)
    rw [@edist_dist (Space p m) d.toPseudoMetricSpace,
      @edist_dist (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace] at he
    simpa only [ENNReal.toReal_ofReal (@dist_nonneg (Space p m) d.toPseudoMetricSpace x y),
      ENNReal.toReal_ofReal (@dist_nonneg (Space p m)
        (cartesianMetricSpace p m).toPseudoMetricSpace x y)] using he
  apply MetricSpace.ext
  exact congrArg (@Dist.mk (Space p m)) (funext fun x => funext fun y => hdist x y)

end
end RicciVerification.Cartesian
