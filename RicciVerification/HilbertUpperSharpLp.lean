module

public import RicciVerification.HilbertUpperMixedDistance
public import RicciVerification.HilbertUpperAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The source's sharp finite-configuration upper embedding into an
actual scalar real `L^s` space for every finite `s≥2`. Gaussian packet
bounds, relative group displacement, finite scale summation, the actual
Riemannian distance and scalar target assembly are all proved inputs.
No wavepacket estimate or embedding assertion is a hypothesis. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open RicciVerification.HilbertVertical RicciVerification.Lattice
  RicciVerification.Cartesian RicciVerification.Cartesian.Orbit
namespace RicciVerification.HilbertUpper
noncomputable section

theorem source_high_exponent_upper {s : ℝ≥0∞} (hs : 2 ≤ s) (hsTop : s ≠ ∞)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ∃ (N : ℕ) (f : orbitConfiguration p m n → Lp ℝ s
        ((Measure.count : Measure (Fin N)).prod (gaussianReal 0 1))) (a : ℝ), 0 < a ∧
      ∀ x y, a * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ (sharpLsUpperConstant * Real.log (n : ℝ)^(upperProfileExponent s)) * a *
          @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  classical
  letI : Fact (1 ≤ s) := ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hs⟩
  letI : Fintype (orbitConfiguration p m n) := (orbitConfiguration_finite p m n).fintype
  obtain ⟨G, hG⟩ := finite_hilbert_sum_lp_model_fin hsTop
    (mixedConfigurationMap s : orbitConfiguration p m n → MixedTarget s m n)
  have hA := sourceA_pos hn
  refine ⟨Fintype.card (UpperSlots m n), G, 1 / (1120 * sourceA n), by positivity, ?_⟩
  intro x y
  rw [hG]
  exact mixedConfigurationMap_bounds hs hsTop hp hm hn x y

def fullUpperProfileExponent (s : ℝ≥0∞) : ℝ :=
  max 0 (1 / max 2 s.toReal - (1 : ℝ)/4)

theorem singleton_scalar_model {X : Type*} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hsTop : s ≠ ∞) (F : X → GaussianLp s) :
    ∃ G : X → Lp ℝ s ((Measure.count : Measure (Fin 1)).prod (gaussianReal 0 1)),
      ∀ x y, ‖G y - G x‖ = ‖F y - F x‖ := by
  let V : X → PiLp s (fun _ : Fin 1 => GaussianLp s) :=
    fun x => WithLp.toLp s (fun _ => F x)
  refine ⟨fun x => scalarAssembly hsTop (V x), ?_⟩
  intro x y
  rw [scalarAssembly_pair_norm]
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  exact (PiLp.norm_apply_eq_norm hs0 (V y - V x) (0 : Fin 1)).symm

/-- The full source upper power for every `1<s<∞` and for `s=1,m=2`,
with one common positive scale, every `p≥9`, both values of `m`, and
actual scalar real `L^s` targets. The `m=1,s=1` specialization is a valid
upper bound but does not assert that exceptional endpoint's sharp power. -/
theorem source_lp_upper {s : ℝ≥0∞} (hs : 1 ≤ s) (hsTop : s ≠ ∞)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ∃ (N : ℕ) (f : orbitConfiguration p m n → Lp ℝ s
        ((Measure.count : Measure (Fin N)).prod (gaussianReal 0 1))) (a : ℝ), 0 < a ∧
      ∀ x y, a * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ (sharpLsUpperConstant * Real.log (n : ℝ)^(fullUpperProfileExponent s)) * a *
          @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  letI : Fact (1 ≤ s) := ⟨hs⟩
  by_cases hs2 : s ≤ 2
  · obtain ⟨F, a, ha, hF⟩ := source_low_exponent_upper hs hs2 hp hm hn
    obtain ⟨G, hG⟩ := singleton_scalar_model hsTop F
    have hsR : s.toReal ≤ 2 := by simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by norm_num) hs2
    have hexp : fullUpperProfileExponent s = (1 : ℝ)/4 := by
      norm_num [fullUpperProfileExponent, max_eq_left hsR]
    refine ⟨1, G, a, ha, ?_⟩
    intro x y
    rw [hG, hexp]
    refine ⟨(hF x y).1, (hF x y).2.trans ?_⟩
    have hc : 3 * hilbertUpperConstant ≤ sharpLsUpperConstant := by
      norm_num [hilbertUpperConstant, sharpLsUpperConstant]
    have hq : 0 ≤ Real.log (n : ℝ)^((1 : ℝ)/4) := Real.rpow_nonneg (log_nat_pos hn).le _
    have hd : 0 ≤ @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val :=
      @dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace x.val y.val
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hq) ha.le) hd
  · have hs2' : 2 ≤ s := (lt_of_not_ge hs2).le
    have hsR : (2 : ℝ) ≤ s.toReal := by simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hsTop hs2'
    have hexp : fullUpperProfileExponent s = upperProfileExponent s := by
      simp only [fullUpperProfileExponent, upperProfileExponent, max_eq_right hsR]
    simpa only [hexp] using source_high_exponent_upper hs2' hsTop hp hm hn

#print axioms source_high_exponent_upper
#print axioms source_lp_upper

end
end RicciVerification.HilbertUpper
