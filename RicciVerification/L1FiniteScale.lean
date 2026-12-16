module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Actual finite endpoint scale choice. The integer alpha is a genuine
ceiling of an explicit fourth root, is comparable with (log n)^(1/4),
and its alpha^4 insertion stages cover the full actual word-ball central
range after a concrete rescaling. All constants are independent of n. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace RicciVerification.L1Endpoint
noncomputable section

def endpointAlpha (n : ℕ) : ℕ := ⌈(8*Real.log (n : ℝ)+64)^((1 : ℝ)/4)⌉₊+2

lemma endpointAlpha_ge_two (n : ℕ) : 2 ≤ endpointAlpha n := by unfold endpointAlpha;omega

lemma endpoint_log_nat_ge_half {n : ℕ} (hn : 2 ≤ n) : (1/2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
  norm_num at h2
  linarith

lemma endpointAlpha_fourth_lower {n : ℕ} (hn : 2 ≤ n) :
    8*Real.log (n : ℝ)+64 ≤ (endpointAlpha n : ℝ)^4 := by
  have hl := endpoint_log_nat_ge_half hn
  have hb : 0 ≤ 8*Real.log (n : ℝ)+64 := by linarith
  have hc : (8*Real.log (n : ℝ)+64)^((1 : ℝ)/4) ≤ (endpointAlpha n : ℝ) := by
    have hh := Nat.le_ceil ((8*Real.log (n : ℝ)+64)^((1 : ℝ)/4))
    dsimp [endpointAlpha]
    push_cast
    linarith
  have he : ((8*Real.log (n : ℝ)+64)^((1 : ℝ)/4))^4 = 8*Real.log (n : ℝ)+64 := by
    simpa using Real.rpow_inv_natCast_pow hb (by decide : (4 : ℕ) ≠ 0)
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hb _) hc 4
  rwa [he] at hp

lemma endpointAlpha_profile_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ)^((1 : ℝ)/4) ≤ (endpointAlpha n : ℝ) ∧
      (endpointAlpha n : ℝ) ≤ 142*Real.log (n : ℝ)^((1 : ℝ)/4) := by
  have hl := endpoint_log_nat_ge_half hn
  have hl0 : 0 < Real.log (n : ℝ) := by linarith
  have hb : 0 ≤ 8*Real.log (n : ℝ)+64 := by linarith
  have hhalf : (1/2 : ℝ) ≤ Real.log (n : ℝ)^((1 : ℝ)/4) := by
    exact (Real.self_le_rpow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) ≤ 1) (by norm_num : (1/4 : ℝ) ≤ 1)).trans
      (Real.rpow_le_rpow (by norm_num) hl (by norm_num))
  have hlow : Real.log (n : ℝ)^((1 : ℝ)/4) ≤ (8*Real.log (n : ℝ)+64)^((1 : ℝ)/4) :=
    Real.rpow_le_rpow hl0.le (by linarith) (by norm_num)
  have hhigh : (8*Real.log (n : ℝ)+64)^((1 : ℝ)/4) ≤ 136*Real.log (n : ℝ)^((1 : ℝ)/4) := by
    have hbnd := Real.rpow_le_rpow hb (show 8*Real.log (n : ℝ)+64 ≤ 136*Real.log (n : ℝ) by linarith)
      (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 136) hl0.le] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 136) (by norm_num : (1/4 : ℝ) ≤ 1))
      (Real.rpow_nonneg hl0.le _))
  have hc := Nat.le_ceil ((8*Real.log (n : ℝ)+64)^((1 : ℝ)/4))
  have hcu := Nat.ceil_lt_add_one (Real.rpow_nonneg hb ((1 : ℝ)/4))
  dsimp [endpointAlpha]
  push_cast
  constructor <;> linarith

/-- The actual inverse alpha has the source epsilon_n size, uniformly. -/
theorem endpointAlpha_times_epsilon {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ (endpointAlpha n : ℝ)*Real.log (n : ℝ)^(-(1 : ℝ)/4) ∧
      (endpointAlpha n : ℝ)*Real.log (n : ℝ)^(-(1 : ℝ)/4) ≤ 142 := by
  have hl : 0 < Real.log (n : ℝ) := by linarith [endpoint_log_nat_ge_half hn]
  have hε : 0 ≤ Real.log (n : ℝ)^(-(1 : ℝ)/4) := Real.rpow_nonneg hl.le _
  have he : Real.log (n : ℝ)^((1 : ℝ)/4)*Real.log (n : ℝ)^(-(1 : ℝ)/4) = 1 := by
    rw [←Real.rpow_add hl]
    norm_num
  have hb := endpointAlpha_profile_bounds hn
  constructor
  · have hh := mul_le_mul_of_nonneg_right hb.1 hε
    rwa [he] at hh
  · have hh := mul_le_mul_of_nonneg_right hb.2 hε
    simpa only [mul_assoc,he,mul_one] using hh

/-- The actual finite source stage range strictly exceeds the entire
word-ball central aspect ratio with a fixed generous factor. -/
theorem endpointAlpha_central_range {n ρ : ℕ} (hn : 2 ≤ n) (hρ : 2 ≤ ρ) :
    40*(n : ℝ)^2 < ((ρ : ℝ)^2)^(endpointAlpha n^4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hl := endpoint_log_nat_ge_half hn
  have hrl := endpoint_log_nat_ge_half hρ
  have hrlog : 1 ≤ Real.log ((ρ : ℝ)^2) := by rw [Real.log_pow];norm_num only [Nat.cast_ofNat];nlinarith
  have hN := endpointAlpha_fourth_lower hn
  have h40 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
  have hlog : Real.log (40*(n : ℝ)^2) < Real.log (((ρ : ℝ)^2)^(endpointAlpha n^4)) := by
    rw [Real.log_mul (by norm_num : (40 : ℝ) ≠ 0) (pow_ne_zero 2 hn0.ne'),Real.log_pow,Real.log_pow,Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [pow_nonneg (Nat.cast_nonneg (endpointAlpha n) : (0 : ℝ) ≤ endpointAlpha n) 4]
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).1 hlog

#print axioms endpointAlpha_fourth_lower
#print axioms endpointAlpha_profile_bounds
#print axioms endpointAlpha_times_epsilon
#print axioms endpointAlpha_central_range

end
end RicciVerification.L1Endpoint
