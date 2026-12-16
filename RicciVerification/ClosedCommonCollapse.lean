module

public import RicciVerification.ClosedGHParameter
public import RicciVerification.CompactNormalizedGeometry
public import RicciVerification.ComparisonGHLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two actual closed families collapse by the same meridian map.
For the exact source choice S=n^32, their canonical GH distances are
comparable and the actual surjective maps have a common vanishing
pair-distance error. The actual finite pole images lie in its zero fibre.
This component does not assume or assert the separate L1 endpoint.
Canonical compact/comparison path-metric and GH proofs are reused with
attribution from the pinned Mathlib/Tau Ceti geometry development. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Closed
noncomputable section

 def comparisonDelta (p m n : ℕ) : ℝ :=
    Comparison.normalizedGHDistance p m (Pointed.growingCap n)

 theorem comparisonDelta_bounds {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    1/(150*Real.pi*(n : ℝ)^16) ≤ comparisonDelta p m n ∧
      comparisonDelta p m n ≤ 4/(n : ℝ)^16 := by
  have hs : 1 ≤ Pointed.growingCap n := (by norm_num : (1 : ℝ) ≤ 16).trans
    (Pointed.growingCap_sufficient hn)
  simpa only [comparisonDelta,growingCap_sqrt] using
    Comparison.normalizedGHDistance_two_sided (m := m) hp hs

 /-- Both parameters are actual normalized GH distances on the same manifold. -/
 theorem collapse_parameters_comparable {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    comparisonDelta p m n ≤ (600*Real.pi)*delta p m n ∧
      delta p m n ≤ (600*Real.pi)*comparisonDelta p m n := by
  have hg := delta_bounds (m := m) hp hn
  have hh := comparisonDelta_bounds (m := m) hp hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (600*Real.pi)*(1/(150*Real.pi*(n : ℝ)^16)) = 4/(n : ℝ)^16 := by
    field_simp [Real.pi_pos.ne',hn0.ne']
    <;> ring
  have hc : 0 ≤ 600*Real.pi := by positivity
  constructor
  · exact hh.2.trans (he.symm.trans_le (mul_le_mul_of_nonneg_left hg.1 hc))
  · exact hg.2.trans (he.symm.trans_le (mul_le_mul_of_nonneg_left hh.1 hc))

 /-- The actual maps agree, although the two ambient path metrics differ. -/
 theorem same_meridian_projection {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (x : Compact.Manifold p m) :
    Compact.normalizedProjection hS x = Comparison.normalizedProjection hS x := by
  apply Subtype.ext
  rfl

 /-- A single actual surjective meridian map approximates all pair distances
 in both diameter-one metrics with the same explicit error. -/
 theorem both_meridian_approximations {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    Function.Surjective (@Compact.normalizedProjection p m (Pointed.growingCap n)
      (Pointed.growingCap_pos hn)) ∧
    (∀ x y : Compact.Manifold p m,
      |@dist (Compact.Manifold p m)
          (Compact.normalizedMetricSpace p m (Pointed.growingCap n)
            (Pointed.growingCap_pos hn)).toDist x y -
        dist (Compact.normalizedProjection (Pointed.growingCap_pos hn) x)
          (Compact.normalizedProjection (Pointed.growingCap_pos hn) y)| ≤ 8/(n : ℝ)^16) ∧
    (∀ x y : Compact.Manifold p m,
      |@dist (Compact.Manifold p m)
          (Comparison.normalizedMetricSpace p m (Pointed.growingCap n)
            (Pointed.growingCap_pos hn)).toDist x y -
        dist (Compact.normalizedProjection (Pointed.growingCap_pos hn) x)
          (Compact.normalizedProjection (Pointed.growingCap_pos hn) y)| ≤ 8/(n : ℝ)^16) := by
  have hs : 1 ≤ Pointed.growingCap n := (by norm_num : (1 : ℝ) ≤ 16).trans
    (Pointed.growingCap_sufficient hn)
  refine ⟨Compact.normalizedProjection_surjective _,?_,?_⟩
  · intro x y
    simpa only [growingCap_sqrt] using
      Compact.normalized_pair_distance_bound (m := m) (by omega : p ≠ 0) hs x y
  · intro x y
    simpa only [←same_meridian_projection,growingCap_sqrt] using
      Comparison.normalized_pair_distance_bound (m := m) (by omega : p ≠ 0) hs x y

 theorem meridian_error_tendsto_zero :
    Tendsto (fun n : ℕ => 8/(n : ℝ)^16) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using
    (Pointed.tendsto_growing_inv_pow (k := 16) (by decide)).const_mul 8

 /-- Every point of the same actual finite image is in the zero fibre. -/
 theorem configuration_in_zero_fibre {p m n : ℕ} (hn : 2 ≤ n)
    (x : configuration p m n hn) :
    (Compact.normalizedProjection (Pointed.growingCap_pos hn) x.val : ℝ) = 0 := by
  have hfirst := configuration_in_pole hn x
  have hheight : Compact.height x.val = 1 := by
    change (x.val.1 : Compact.PoleAmbient p) 0 = 1
    rw [hfirst]
    simp [Pointed.sphereBasepoint,PiLp.single_apply]
  change Pointed.growingCap n * Real.arccos (Compact.height x.val) /
    (Real.pi*Pointed.growingCap n) = 0
  rw [hheight,Real.arccos_one,mul_zero,zero_div]

#print axioms comparisonDelta_bounds
#print axioms collapse_parameters_comparable
#print axioms same_meridian_projection
#print axioms both_meridian_approximations
#print axioms meridian_error_tendsto_zero
#print axioms configuration_in_zero_fibre

end
end RicciVerification.Closed
