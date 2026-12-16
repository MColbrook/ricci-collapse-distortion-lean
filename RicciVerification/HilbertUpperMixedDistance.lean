module

public import RicciVerification.HilbertUpperLogProfile
public import RicciVerification.HilbertUpperFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The full source-domain distance bounds for the actual mixed packet map.
Every distance uses the explicit constructed Riemannian metric. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice
  RicciVerification.Cartesian RicciVerification.Cartesian.Orbit
namespace RicciVerification.HilbertUpper
noncomputable section

def sharpLsUpperConstant : ℝ := 2419200000

theorem sharpLsUpperConstant_pos : 0 < sharpLsUpperConstant := by norm_num [sharpLsUpperConstant]

theorem mixedMap_ambient_bounds {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs : 2 ≤ s) (hsTop : s ≠ ∞) {p m n : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (h k : Point m) (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    (1 / (1120 * sourceA n)) * orbitDistance p n h k ≤ ‖mixedMap s n h - mixedMap s n k‖ ∧
      ‖mixedMap s n h - mixedMap s n k‖ ≤
        (sharpLsUpperConstant * Real.log (n : ℝ)^(upperProfileExponent s)) *
          (1 / (1120 * sourceA n)) * orbitDistance p n h k := by
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> norm_num
  have hA := sourceA_pos hn
  have hlog := log_nat_pos hn
  have hq : 0 ≤ Real.log (n : ℝ)^(upperProfileExponent s) := Real.rpow_nonneg hlog.le _
  have hgeom := source_lemma_3_2_pair hp hm hn hh hk
  change (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) / 30000 ≤
      orbitDistance p n h k / sourceA n ∧ orbitDistance p n h k / sourceA n ≤
        8 * (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) at hgeom
  have hPhiLo := mixedMap_profile_lower s hm2 hn h k hh hk
  have hPhiHi := mixedMap_profile_upper hs hsTop hm2 hn h k
  have hP0 : 0 ≤ horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)| :=
    add_nonneg (add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _))
      (mul_nonneg (sourceEpsilon_pos hn).le (Real.sqrt_nonneg _))
  have hsharp : ‖mixedMap s n h - mixedMap s n k‖ ≤
      72 * Real.log (n : ℝ)^(upperProfileExponent s) *
        (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) := by
    have hb := mul_le_mul_of_nonneg_right (upper_scale_factor hs hsTop hn)
      (show 0 ≤ 4 * (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) by positivity)
    nlinarith
  constructor
  · have hg := (div_le_iff₀ hA).mp hgeom.2
    have hd : orbitDistance p n h k / (1120 * sourceA n) ≤ ‖mixedMap s n h - mixedMap s n k‖ := by
      apply (div_le_iff₀ (show 0 < 1120 * sourceA n by positivity)).mpr
      nlinarith
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hd
  · have hP := (div_le_iff₀ (by norm_num : (0 : ℝ) < 30000)).mp hgeom.1
    have hmul := mul_le_mul_of_nonneg_left hP (show 0 ≤ 72 * Real.log (n : ℝ)^(upperProfileExponent s) by positivity)
    calc
      _ ≤ 72 * Real.log (n : ℝ)^(upperProfileExponent s) *
          (orbitDistance p n h k / sourceA n * 30000) := hsharp.trans hmul
      _ = _ := by unfold sharpLsUpperConstant; field_simp [hA.ne']; ring

def mixedConfigurationMap (s : ℝ≥0∞) {p m n : ℕ}
    (q : orbitConfiguration p m n) : MixedTarget s m n := mixedMap s n (configurationIndex q)

theorem mixedConfigurationMap_bounds {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs : 2 ≤ s) (hsTop : s ≠ ∞) {p m n : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (x y : orbitConfiguration p m n) :
    (1 / (1120 * sourceA n)) * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤
      ‖mixedConfigurationMap s y - mixedConfigurationMap s x‖ ∧
    ‖mixedConfigurationMap s y - mixedConfigurationMap s x‖ ≤
      (sharpLsUpperConstant * Real.log (n : ℝ)^(upperProfileExponent s)) *
        (1 / (1120 * sourceA n)) * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  have hb := mixedMap_ambient_bounds hs hsTop hp hm hn (configurationIndex x) (configurationIndex y)
    (configurationIndex_mem x) (configurationIndex_mem y)
  rw [configurationIndex_point x, configurationIndex_point y]
  change (1 / (1120 * sourceA n)) * orbitDistance p n (configurationIndex x) (configurationIndex y) ≤
      ‖mixedMap s n (configurationIndex y) - mixedMap s n (configurationIndex x)‖ ∧
    ‖mixedMap s n (configurationIndex y) - mixedMap s n (configurationIndex x)‖ ≤
      (sharpLsUpperConstant * Real.log (n : ℝ)^(upperProfileExponent s)) *
        (1 / (1120 * sourceA n)) * orbitDistance p n (configurationIndex x) (configurationIndex y)
  rw [norm_sub_rev (mixedMap s n (configurationIndex y)) (mixedMap s n (configurationIndex x))]
  exact hb

#print axioms sharpLsUpperConstant_pos
#print axioms mixedMap_ambient_bounds
#print axioms mixedConfigurationMap_bounds

end
end RicciVerification.HilbertUpper
