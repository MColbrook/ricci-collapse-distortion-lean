module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuine natural-parameter choice for every sufficiently small volume.
The threshold is fixed before v, and n is the natural floor of
exp((log(b/2)+log(1/v))/k). It simultaneously preserves a volume margin,
any prescribed eventual threshold, and the logarithmic obstruction rate.
Only canonical proof-producing real exponential/logarithm/floor theorems
from pinned Mathlib (Apache-2.0) are used; no numerical execution is trusted.
This arithmetic component does not assume or assert a geometric obstruction. -/
@[expose] public section
set_option maxHeartbeats 1000000

namespace RicciVerification.Geometry
noncomputable section

 theorem small_volume_parameter_selection {k N : ℕ} (hk : 0 < k)
    {b : ℝ} (hb : 0 < b) :
    ∃ v0 : ℝ, 0 < v0 ∧ v0 ≤ 1 ∧ ∀ v : ℝ, 0 < v → v < v0 →
      ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
        2*v ≤ b/(n : ℝ)^k ∧ Real.log (1/v)/(2*(k : ℝ)) ≤ Real.log (n : ℝ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let a : ℝ := |Real.log (b/2)|+(k : ℝ)*Real.log 2+(k : ℝ)*((N : ℝ)+2)+1
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨Real.exp (-2*a),Real.exp_pos _,?_,?_⟩
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · intro v hv hv0
    let t : ℝ := Real.log (1/v)
    have ht : 2*a < t := by
      have h := Real.log_lt_log hv hv0
      rw [Real.log_exp] at h
      dsimp only [t]
      rw [one_div,Real.log_inv]
      linarith
    let q : ℝ := (Real.log (b/2)+t)/(k : ℝ)
    let r : ℝ := Real.exp q
    let n : ℕ := ⌊r⌋₊
    have hr : 0 < r := Real.exp_pos q
    have hb2 : 0 < b/2 := div_pos hb (by norm_num)
    have habs : -|Real.log (b/2)| ≤ Real.log (b/2) := neg_abs_le _
    have habs0 : 0 ≤ |Real.log (b/2)| := abs_nonneg _
    have hklog : 0 ≤ (k : ℝ)*Real.log 2 := mul_nonneg hkR.le hl2
    have hq : (N : ℝ)+2 ≤ q := by
      apply (le_div_iff₀ hkR).2
      dsimp only [a] at ht
      nlinarith
    have hR : (N : ℝ)+3 ≤ r := by
      have h := Real.add_one_le_exp q
      dsimp only [r]
      linarith
    have hR2 : 2 ≤ r := by linarith
    have hnN : N ≤ n := (Nat.le_floor_iff hr.le).2 (by linarith)
    have hn2 : 2 ≤ n := (Nat.le_floor_iff hr.le).2 (by norm_num; linarith)
    have hnR : (n : ℝ) ≤ r := Nat.floor_le hr.le
    have hnhalf : r/2 ≤ (n : ℝ) := by
      have h := Nat.sub_one_lt_floor r
      change r-1 < (n : ℝ) at h
      linarith
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn2)
    have hlog := Real.log_le_log (div_pos hr (by norm_num : (0 : ℝ)<2)) hnhalf
    rw [Real.log_div hr.ne' (by norm_num : (2 : ℝ)≠0)] at hlog
    have hlogr : Real.log r = q := Real.log_exp q
    rw [hlogr] at hlog
    have hqmul : (k : ℝ)*q = Real.log (b/2)+t := by
      dsimp only [q]
      field_simp [hkR.ne']
    have hlogmul := mul_le_mul_of_nonneg_left hlog hkR.le
    have hrate : t/(2*(k : ℝ)) ≤ Real.log (n : ℝ) := by
      apply (div_le_iff₀ (mul_pos (by norm_num) hkR)).2
      dsimp only [a] at ht
      nlinarith
    have hrpow : r^k = b/(2*v) := by
      dsimp only [r]
      rw [← Real.exp_natCast_mul,hqmul,Real.exp_add,Real.exp_log hb2]
      dsimp only [t]
      rw [Real.exp_log (one_div_pos.mpr hv)]
      ring
    have hnpow : (n : ℝ)^k ≤ b/(2*v) :=
      (pow_le_pow_left₀ hnpos.le hnR k).trans_eq hrpow
    have hvolume : 2*v ≤ b/(n : ℝ)^k := by
      apply (le_div_iff₀ (pow_pos hnpos k)).2
      have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hv)).mp hnpow
      nlinarith only [h]
    exact ⟨n,hnN,hn2,hvolume,hrate⟩

#print axioms small_volume_parameter_selection

end
end RicciVerification.Geometry
