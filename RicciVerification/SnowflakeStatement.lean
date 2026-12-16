module

public import RicciVerification.SnowflakeHilbert
public import RicciVerification.MetricUniqueness

/-! Statement fidelity for the Hilbert component of Corollary 7.2. The
ambient distance belongs explicitly to any genuine metric realization of
the exact source tensor. Its checked uniqueness transports the constructed
proof, and the checked existence theorem ensures that this is nonvacuous.
The L1 half of the source corollary remains a separate obligation. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold

namespace RicciVerification.Cartesian
noncomputable section

theorem source_hilbert_snowflake_lower {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) (∞ : ℕ∞ω)
      (Space p m) (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q))
    (d : MetricSpace (Space p m)) (hg : IsPaperMetric p m g d)
    {α D a : ℝ} (hα : 1/2 ≤ α) (hα1 : α < 1) (ha : 0 < a) (hD : 0 ≤ D)
    (f : Space p m → H)
    (hf : ∀ x y, a * (@dist (Space p m) d.toDist x y)^α ≤ ‖f y-f x‖ ∧
      ‖f y-f x‖ ≤ D * a * (@dist (Space p m) d.toDist x y)^α) :
    HilbertVertical.hilbertSnowflakeConstant * (1-α)^(-(1 : ℝ)/4) ≤ D := by
  obtain ⟨_, hd⟩ := isPaperMetric_unique g d hg
  subst d
  exact HilbertVertical.source_rclike_hilbert_snowflake_distortion_lower
    (𝕜 := 𝕜) hp hm hα hα1 ha hD f hf

#print axioms source_hilbert_snowflake_lower

end
end RicciVerification.Cartesian
