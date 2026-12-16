module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimates for the source snowflake argument. The only analytic
identities reused here are Mathlib's kernel-checked real power, logarithm,
exponential and natural ceiling lemmas (Apache-2.0, pinned in the manifest).
The estimates expose a coarse absolute constant, without a numerical oracle.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Snowflake
noncomputable section

/-- An explicit absolute loss for the polynomial ambient aspect bound. -/
def aspectLoss : ℝ := 23040000 * Real.exp 2

theorem aspectLoss_pos : 0 < aspectLoss := by unfold aspectLoss; positivity

/-- Transfer a distortion estimate for d^(1-δ) to the original distance on
an interval of positive distances. Both scales and every factor are explicit. -/
theorem pair_transfer {L U d δ s D v : ℝ}
    (hL : 0 < L) (hLd : L ≤ d) (hdU : d ≤ U) (hδ : 0 ≤ δ)
    (hs : 0 < s) (hD : 0 ≤ D)
    (hmap : s * d^(1-δ) ≤ v ∧ v ≤ D * s * d^(1-δ)) :
    (s / U^δ) * d ≤ v ∧ v ≤ (D * (U/L)^δ) * (s / U^δ) * d := by
  have hd : 0 < d := hL.trans_le hLd
  have hU : 0 < U := hd.trans_le hdU
  have hLp := Real.rpow_pos_of_pos hL δ
  have hdp := Real.rpow_pos_of_pos hd δ
  have hUp := Real.rpow_pos_of_pos hU δ
  have hLU := Real.rpow_le_rpow hL.le hLd hδ
  have hdU' := Real.rpow_le_rpow hd.le hdU hδ
  have he : d^(1-δ) = d / d^δ := by rw [Real.rpow_sub hd, Real.rpow_one]
  rw [he] at hmap
  constructor
  · have hb := div_le_div_of_nonneg_left hd.le hdp hdU'
    have hb' := mul_le_mul_of_nonneg_left hb hs.le
    have heq : s / U^δ * d = s * (d / U^δ) := by ring
    rw [heq]
    exact hb'.trans hmap.1
  · have hb := div_le_div_of_nonneg_left hd.le hLp hLU
    have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg hD hs.le)
    calc
      v ≤ D * s * (d / L^δ) := hmap.2.trans hb'
      _ = (D * (U/L)^δ) * (s / U^δ) * d := by
        rw [Real.div_rpow hU.le hL.le]
        field_simp

/-- Choosing ceil(exp(1/δ)) controls the polynomial aspect loss uniformly.
This is the optimization behind the exponent in the snowflake corollary. -/
theorem exists_optimized_index {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n : ℕ, 2 ≤ n ∧ 1/δ ≤ Real.log (n : ℝ) ∧
      (5760000 * (n : ℝ)^2)^δ ≤ aspectLoss := by
  let n : ℕ := ⌈Real.exp (1/δ)⌉₊
  have he : 0 < Real.exp (1/δ) := Real.exp_pos _
  have he1 : 1 < Real.exp (1/δ) := Real.one_lt_exp_iff.mpr (by positivity)
  have hn : 2 ≤ n := by
    change 1 + 1 ≤ ⌈Real.exp (1/δ)⌉₊
    exact Nat.add_one_le_ceil_iff.mpr (by simpa using he1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnlo : Real.exp (1/δ) ≤ (n : ℝ) := Nat.le_ceil _
  have hnhi : (n : ℝ) ≤ 2 * Real.exp (1/δ) := by
    have hceil := Nat.ceil_lt_add_one he.le
    change (n : ℝ) < Real.exp (1/δ) + 1 at hceil
    linarith
  have hlog : 1/δ ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log he hnlo
  have hsq : (n : ℝ)^2 ≤ 4 * (Real.exp (1/δ))^2 := by nlinarith
  have hexp : (Real.exp (1/δ))^2 = Real.exp (2/δ) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hsq
  have hbase : 5760000 * (n : ℝ)^2 ≤ 23040000 * Real.exp (2/δ) := by nlinarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 5760000 * (n : ℝ)^2) hbase hδ.le
  have hconst : (23040000 : ℝ)^δ ≤ 23040000 :=
    Real.rpow_le_self_of_one_le (by norm_num) hδ1
  have hexppow : (Real.exp (2/δ))^δ = Real.exp 2 := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  refine ⟨n, hn, hlog, hpow.trans ?_⟩
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 23040000) (Real.exp_pos _).le, hexppow]
  exact mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

#print axioms pair_transfer
#print axioms exists_optimized_index

end
end RicciVerification.Snowflake
