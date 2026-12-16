module

public import RicciVerification.HilbertUpperMixedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact logarithmic power in the source finite-profile upper bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped ENNReal
open RicciVerification.Lattice
namespace RicciVerification.HilbertUpper
noncomputable section

def upperProfileExponent (s : ℝ≥0∞) : ℝ := max 0 (1 / s.toReal - (1 : ℝ)/4)

theorem logarithmic_power_comparison {l a : ℝ} (hl : (1 : ℝ)/2 ≤ l)
    (ha0 : 0 ≤ a) (ha2 : a ≤ (1 : ℝ)/2) :
    1 ≤ 2 * l^(max 0 (a - (1 : ℝ)/4)) ∧
      l^(a - (1 : ℝ)/4) ≤ 2 * l^(max 0 (a - (1 : ℝ)/4)) := by
  have hl0 : 0 < l := by linarith
  let b := max 0 (a - (1 : ℝ)/4)
  have hb0 : 0 ≤ b := le_max_left _ _
  have hb1 : b ≤ 1 := max_le (by norm_num) (by linarith)
  have hr0 : a - (1 : ℝ)/4 - b ≤ 0 := by dsimp [b]; exact sub_nonpos.mpr (le_max_right _ _)
  have hr1 : -1 ≤ a - (1 : ℝ)/4 - b := by
    dsimp [b]
    rcases le_total 0 (a - (1 : ℝ)/4) with h | h <;>
      simp only [max_eq_right h, max_eq_left h] <;> linarith
  have hinv : l⁻¹ ≤ 2 := by
    calc
      _ = 1 / l := by rw [one_div]
      _ ≤ 1 / ((1 : ℝ)/2) := one_div_le_one_div_of_le (by norm_num) hl
      _ = 2 := by norm_num
  have hbhalf : (1 : ℝ)/2 ≤ l^b := by
    by_cases h : 1 ≤ l
    · have hpow := Real.one_le_rpow h hb0
      linarith
    · have hpow := Real.rpow_le_rpow_of_exponent_ge hl0 (le_of_not_ge h) hb1
      simp only [Real.rpow_one] at hpow
      exact hl.trans hpow
  have hratio : l^(a - (1 : ℝ)/4 - b) ≤ 2 := by
    by_cases h : 1 ≤ l
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h hr0).trans (by norm_num)
    · have hpow := Real.rpow_le_rpow_of_exponent_ge hl0 (le_of_not_ge h) hr1
      exact hpow.trans (by simpa only [Real.rpow_neg_one] using hinv)
  constructor
  · change 1 ≤ 2 * l^b
    linarith
  · change l^(a - (1 : ℝ)/4) ≤ 2 * l^b
    calc
      _ = l^b * l^(a - (1 : ℝ)/4 - b) := by rw [← Real.rpow_add hl0]; congr 1; ring
      _ ≤ l^b * 2 := mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hl0.le _)
      _ = _ := by ring

theorem upper_scale_factor {s : ℝ≥0∞} (hs : 2 ≤ s) (hsTop : s ≠ ∞)
    {n : ℕ} (hn : 2 ≤ n) :
    1 + sourceEpsilon n * (upperJ n + 1 : ℝ)^(1 / s.toReal) ≤
      18 * Real.log (n : ℝ)^(upperProfileExponent s) := by
  have hsR : (2 : ℝ) ≤ s.toReal := by exact_mod_cast (ENNReal.toReal_mono hsTop hs)
  have hsR0 : 0 < s.toReal := by linarith
  have ha0 : 0 ≤ 1 / s.toReal := by positivity
  have ha2 : 1 / s.toReal ≤ (1 : ℝ)/2 := (div_le_div_iff₀ hsR0 (by norm_num)).mpr (by linarith)
  have hl := log_nat_pos hn
  have hE := sourceEpsilon_pos hn
  have hJ := Real.rpow_le_rpow (by positivity : 0 ≤ (upperJ n + 1 : ℝ)) (upper_scale_count hn) ha0
  have h8 : (8 : ℝ)^(1 / s.toReal) ≤ 8 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  have hprod : sourceEpsilon n * (upperJ n + 1 : ℝ)^(1 / s.toReal) ≤
      8 * Real.log (n : ℝ)^(1 / s.toReal - (1 : ℝ)/4) := by
    calc
      _ ≤ sourceEpsilon n * (8 * Real.log (n : ℝ))^(1 / s.toReal) :=
        mul_le_mul_of_nonneg_left hJ hE.le
      _ = sourceEpsilon n * ((8 : ℝ)^(1 / s.toReal) * Real.log (n : ℝ)^(1 / s.toReal)) := by
        rw [Real.mul_rpow (by norm_num) hl.le]
      _ ≤ sourceEpsilon n * (8 * Real.log (n : ℝ)^(1 / s.toReal)) := by gcongr
      _ = 8 * Real.log (n : ℝ)^(1 / s.toReal - (1 : ℝ)/4) := by
        change Real.log (n : ℝ)^(-(1 : ℝ)/4) * (8 * Real.log (n : ℝ)^(1 / s.toReal)) = _
        rw [mul_left_comm, ← Real.rpow_add hl]
        congr 1
        ring
  have hc := logarithmic_power_comparison (log_nat_ge_half hn) ha0 ha2
  unfold upperProfileExponent
  nlinarith

#print axioms logarithmic_power_comparison
#print axioms upper_scale_factor

end
end RicciVerification.HilbertUpper
