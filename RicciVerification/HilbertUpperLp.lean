module

public import RicciVerification.HilbertUpperReal
public import TauCeti.Probability.Distributions.Gaussian.HilbertEmbedding

/-! The source's Gaussian transfer of its finite Hilbert embedding to real
`L^s`, including the `m=2,s=1` upper bound. The Gaussian linear isometry
is reused, with attribution, from the Tau Ceti contributors' Apache-2.0
`Probability/Distributions/Gaussian/HilbertEmbedding.lean` at pinned
revision c7c4564a2d2b8569c6b0b754ab2de02515355909. Its actual construction
uses independent standard Gaussians and their proved absolute moments.
This verifies the sharp upper component for `1≤s≤2`; it does not assert
the source's stronger powers for `s>2` or its bounded `m=1,s=1` endpoint. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped ENNReal
open MeasureTheory ProbabilityTheory
open RicciVerification.HilbertVertical RicciVerification.Lattice
  RicciVerification.Cartesian RicciVerification.Cartesian.Orbit
namespace RicciVerification.HilbertUpper
noncomputable section

/-- The Gaussian transfer preserves every pair distance and the common
scale. The target and its measure are concrete, real, and atomless. -/
theorem source_low_exponent_upper {s : ℝ≥0∞} (hs : 1 ≤ s) (hs2 : s ≤ 2)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ∃ (f : orbitConfiguration p m n → Lp ℝ s (gaussianReal 0 1)) (a : ℝ), 0 < a ∧
      ∀ x y, a * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ ((3 * hilbertUpperConstant) * Real.log (n : ℝ)^((1 : ℝ)/4)) * a *
          @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  letI : Fact (1 ≤ s) := ⟨hs⟩
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsTop : s ≠ ∞ := (hs2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  obtain ⟨N, f, a, ha, hf⟩ := source_hilbert_upper_sharp hp hm hn
  obtain ⟨J⟩ := Measure.exists_linearIsometry_Lp_real_of_nullSingleton
    (gaussianReal 0 1) (EuclideanSpace ℝ (Fin N)) hsTop
  refine ⟨J ∘ f, a, ha, ?_⟩
  intro x y
  simpa only [Function.comp_apply, ← J.map_sub, J.norm_map] using hf x y

/-- The `m=2,L^1` upper component in the stated real `L^1` target. -/
theorem source_m2_l1_upper {p n : ℕ} (hp : 9 ≤ p) (hn : 2 ≤ n) :
    ∃ (f : orbitConfiguration p 2 n → Lp ℝ 1 (gaussianReal 0 1)) (a : ℝ), 0 < a ∧
      ∀ x y, a * @dist (Space p 2) (cartesianMetricSpace p 2).toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ ((3 * hilbertUpperConstant) * Real.log (n : ℝ)^((1 : ℝ)/4)) * a *
          @dist (Space p 2) (cartesianMetricSpace p 2).toDist x.val y.val :=
  source_low_exponent_upper (by norm_num) (by norm_num) hp (Or.inr rfl) hn

#print axioms source_low_exponent_upper
#print axioms source_m2_l1_upper

end
end RicciVerification.HilbertUpper
