module

public import RicciVerification.ClosedFiniteConfiguration
public import RicciVerification.CompactGHLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact canonical Gromov--Hausdorff parameter for S=n^32 and its
logarithmic comparison. Delta is the actual GH distance of the actual
normalized compact metric to the unit interval. The constants use exact
real logarithms; no approximate numerical logarithm or external
execution supports these inequalities. No distortion lower is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Closed
noncomputable section

 def delta (p m n : ℕ) : ℝ := Compact.normalizedGHDistance p m (Pointed.growingCap n)
 def logarithmicFactor : ℝ := 16+|Real.log (150*Real.pi)|/Real.log 2

 theorem growingCap_sqrt (n : ℕ) : Real.sqrt (Pointed.growingCap n) = (n : ℝ)^16 := by
  have h : Pointed.growingCap n = ((n : ℝ)^16)^2 := by dsimp [Pointed.growingCap];ring
  rw [h,Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg n) 16)]

 theorem delta_bounds {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    1/(150*Real.pi*(n : ℝ)^16) ≤ delta p m n ∧ delta p m n ≤ 4/(n : ℝ)^16 := by
  have hs : 1 ≤ Pointed.growingCap n := (by norm_num : (1 : ℝ) ≤ 16).trans
    (Pointed.growingCap_sufficient hn)
  simpa only [delta,growingCap_sqrt] using Compact.normalizedGHDistance_two_sided (m := m) hp hs

 theorem delta_pos_lt_one {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    0 < delta p m n ∧ delta p m n < 1 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hb := delta_bounds (m := m) hp hn
  have hpow : (4 : ℝ) < (n : ℝ)^16 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnR 16
    norm_num at h
    linarith
  exact ⟨(one_div_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (pow_pos hn0 16))).trans_le hb.1,
    hb.2.trans_lt ((div_lt_one (pow_pos hn0 16)).2 hpow)⟩

 theorem logarithmicFactor_pos : 0 < logarithmicFactor := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only [logarithmicFactor]
  positivity

 theorem log_delta_le_log_parameter {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    Real.log (1/delta p m n) ≤ logarithmicFactor*Real.log (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd := (delta_pos_lt_one (m := m) hp hn).1
  have hc : 0 < 150*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < 150*Real.pi*(n : ℝ)^16 := mul_pos hc (pow_pos hn0 16)
  have hb := (div_le_iff₀ hden).mp (delta_bounds (m := m) hp hn).1
  have hi : 1/delta p m n ≤ 150*Real.pi*(n : ℝ)^16 :=
    (div_le_iff₀ hd).2 (by nlinarith only [hb])
  have hl := Real.log_le_log (one_div_pos.mpr hd) hi
  rw [Real.log_mul hc.ne' (pow_ne_zero 16 hn0.ne'),Real.log_pow] at hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hm := mul_le_mul_of_nonneg_left hlogn
    (div_nonneg (abs_nonneg (Real.log (150*Real.pi))) hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at hm
  have ha := le_abs_self (Real.log (150*Real.pi))
  dsimp only [logarithmicFactor]
  nlinarith only [hl,hm,ha]

 theorem log_delta_power_bound {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (1/delta p m n)^β ≤ logarithmicFactor^β*Real.log (n : ℝ)^β := by
  have hd := delta_pos_lt_one (m := m) hp hn
  have hlog : 0 ≤ Real.log (1/delta p m n) :=
    Real.log_nonneg ((one_le_div hd.1).2 hd.2.le)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have h := Real.rpow_le_rpow hlog (log_delta_le_log_parameter (m := m) hp hn) hβ
  rw [Real.mul_rpow logarithmicFactor_pos.le hln] at h
  exact h

/-- A proved n-log lower converts to the actual GH-log lower with one
fixed positive loss, for every nonnegative source power. -/
 theorem lower_bound_in_delta {p m n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n)
    {β c D : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (hbound : c*Real.log (n : ℝ)^β ≤ D) :
    (c/logarithmicFactor^β)*Real.log (1/delta p m n)^β ≤ D := by
  have hK : 0 < logarithmicFactor^β := Real.rpow_pos_of_pos logarithmicFactor_pos β
  calc
    _ ≤ (c/logarithmicFactor^β)*(logarithmicFactor^β*Real.log (n : ℝ)^β) :=
      mul_le_mul_of_nonneg_left (log_delta_power_bound (m := m) hp hn hβ) (div_pos hc hK).le
    _ = c*Real.log (n : ℝ)^β := by field_simp [hK.ne']
    _ ≤ D := hbound

#print axioms growingCap_sqrt
#print axioms delta_bounds
#print axioms delta_pos_lt_one
#print axioms logarithmicFactor_pos
#print axioms log_delta_le_log_parameter
#print axioms log_delta_power_bound
#print axioms lower_bound_in_delta

end
end RicciVerification.Closed
