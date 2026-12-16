module

public import RicciVerification.HilbertVerticalBand
public import RicciVerification.HilbertDistortion
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual dyadic central energies and finite scale count, using Mathlib's
checked geometric sums and integer logarithms (Apache-2.0). -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open RicciVerification.HilbertVertical RicciVerification.Lattice
namespace RicciVerification.HilbertUpper
noncomputable section

def upperJ (n : ℕ) : ℕ := Nat.log 2 n + 2
def centralTerm (z : ℤ) (j : ℕ) : ℝ :=
  (4 : ℝ)^j * ‖phase ((z : ℝ) / (4 : ℝ)^j) - 1‖^2

theorem centralTerm_nonneg (z : ℤ) (j : ℕ) : 0 ≤ centralTerm z j := by
  unfold centralTerm
  positivity

theorem centralTerm_le_small (z : ℤ) (j : ℕ) : centralTerm z j ≤ 4 * (4 : ℝ)^j := by
  have h := norm_phase_sub_one_le_two ((z : ℝ) / (4 : ℝ)^j)
  have hs : ‖phase ((z : ℝ) / (4 : ℝ)^j) - 1‖^2 ≤ 4 := by
    nlinarith [norm_nonneg (phase ((z : ℝ) / (4 : ℝ)^j) - 1)]
  have hm := mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) j)
  simpa only [centralTerm, mul_comm] using hm

theorem centralTerm_le_large (z : ℤ) (j : ℕ) :
    centralTerm z j ≤ (z : ℝ)^2 * (1 / 4 : ℝ)^j := by
  have hp : (0 : ℝ) < (4 : ℝ)^j := by positivity
  have h := norm_phase_sub_one_le_abs ((z : ℝ) / (4 : ℝ)^j)
  have hs : ‖phase ((z : ℝ) / (4 : ℝ)^j) - 1‖^2 ≤ ((z : ℝ) / (4 : ℝ)^j)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr h
  have hm := mul_le_mul_of_nonneg_left hs hp.le
  have he : (4 : ℝ)^j * ((z : ℝ) / (4 : ℝ)^j)^2 = (z : ℝ)^2 * (1 / 4 : ℝ)^j := by
    rw [one_div_pow]
    field_simp
    <;> ring
  simpa only [centralTerm, he] using hm

theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp only [Nat.cast_natAbs, Int.cast_abs]

theorem central_energy_bound (z : ℤ) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), centralTerm z j) ≤ 16 * |(z : ℝ)| := by
  classical
  by_cases hz : z = 0
  · subst z
    simp [centralTerm]
  let a := Nat.log 4 z.natAbs
  let M := max (J + 1) (a + 1)
  have hapos : z.natAbs ≠ 0 := by simpa using hz
  have hlo : (4 : ℝ)^a ≤ |(z : ℝ)| := by
    have h := Nat.pow_log_le_self 4 hapos
    have h' : (4 : ℝ)^a ≤ (z.natAbs : ℝ) := by exact_mod_cast h
    simpa only [natAbs_cast_real] using h'
  have hhi : |(z : ℝ)| < (4 : ℝ)^(a + 1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) z.natAbs
    have h' : (z.natAbs : ℝ) < (4 : ℝ)^(a + 1) := by exact_mod_cast h
    simpa only [natAbs_cast_real] using h'
  have hhead : (∑ j ∈ Finset.range (a + 1), centralTerm z j) ≤ 8 * (4 : ℝ)^a := by
    have hb := Finset.sum_le_sum (s := Finset.range (a + 1)) (fun j _ => centralTerm_le_small z j)
    rw [← Finset.mul_sum] at hb
    have he := geom_sum_mul (4 : ℝ) (a + 1)
    rw [pow_succ] at he
    norm_num at he
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) a]
  have htail : (∑ j ∈ Finset.Ico (a + 1) M, centralTerm z j) ≤ 2 * |(z : ℝ)| := by
    have hb := Finset.sum_le_sum (s := Finset.Ico (a + 1) M) (fun j _ => centralTerm_le_large z j)
    rw [← Finset.mul_sum] at hb
    have hg := geom_sum_Ico_le_of_lt_one (m := a + 1) (n := M)
      (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1 / 4 : ℝ) < 1)
    have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg (z : ℝ))
    have hp : (0 : ℝ) < (4 : ℝ)^(a + 1) := by positivity
    have he : (z : ℝ)^2 * ((1 / 4 : ℝ)^(a + 1) / (1 - 1/4)) =
        (4 / 3 : ℝ) * (z : ℝ)^2 / (4 : ℝ)^(a + 1) := by
      rw [one_div_pow]
      field_simp
      <;> ring
    rw [he] at hm
    rw [mul_div_assoc] at hm
    have habs : (z : ℝ)^2 ≤ |(z : ℝ)| * (4 : ℝ)^(a + 1) := by
      nlinarith [sq_abs (z : ℝ), mul_le_mul_of_nonneg_left hhi.le (abs_nonneg (z : ℝ))]
    have hquot : (z : ℝ)^2 / (4 : ℝ)^(a + 1) ≤ |(z : ℝ)| :=
      (div_le_iff₀ hp).mpr habs
    nlinarith [abs_nonneg (z : ℝ)]
  have hmono : (∑ j ∈ Finset.range (J + 1), centralTerm z j) ≤
      ∑ j ∈ Finset.range M, centralTerm z j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      (fun j _ _ => centralTerm_nonneg z j)
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => centralTerm z j) (le_max_right (J + 1) (a + 1))
  nlinarith [abs_nonneg (z : ℝ)]

theorem dyadic_square (j : ℕ) : ((2 : ℝ)^j)^2 = (4 : ℝ)^j := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem upper_scale_count {n : ℕ} (hn : 2 ≤ n) : (upperJ n + 1 : ℝ) ≤ 8 * Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hp : (2 : ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hp
  rw [Real.log_pow] at hl
  have htwo := log_nat_ge_half (n := 2) (by omega)
  have hmul := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ Nat.log 2 n)
  have hlog := log_nat_ge_half hn
  simp only [upperJ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

theorem sourceEpsilon_le_two {n : ℕ} (hn : 2 ≤ n) : sourceEpsilon n ≤ 2 := by
  have hlog := log_nat_pos hn
  have hhalf := log_nat_ge_half hn
  unfold sourceEpsilon
  by_cases h1 : 1 ≤ Real.log (n : ℝ)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-(1 : ℝ)/4) ≤ 0)).trans (by norm_num)
  · calc
      _ ≤ Real.log (n : ℝ)^(-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hlog (le_of_not_ge h1) (by norm_num)
      _ = 1 / Real.log (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 2 := (div_le_iff₀ hlog).mpr (by linarith)

theorem exists_central_scale (z : ℤ) (hz : z ≠ 0) :
    ∃ j : ℕ, (4 : ℝ)^j ≤ |(z : ℝ)| ∧ |(z : ℝ)| < (4 : ℝ)^(j + 1) ∧
      Real.sqrt |(z : ℝ)| / 8 ≤ (2 : ℝ)^j * ‖phase ((z : ℝ) / (4 : ℝ)^j) - 1‖ := by
  let j := Nat.log 4 z.natAbs
  have ha : z.natAbs ≠ 0 := by simpa using hz
  have hlo : (4 : ℝ)^j ≤ |(z : ℝ)| := by
    have h : (4 : ℝ)^j ≤ (z.natAbs : ℝ) := by exact_mod_cast Nat.pow_log_le_self 4 ha
    simpa only [natAbs_cast_real] using h
  have hhi : |(z : ℝ)| < (4 : ℝ)^(j + 1) := by
    have h : (z.natAbs : ℝ) < (4 : ℝ)^(j + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) z.natAbs
    simpa only [natAbs_cast_real] using h
  have hp : (0 : ℝ) < (4 : ℝ)^j := by positivity
  have habs : |(z : ℝ) / (4 : ℝ)^j| = |(z : ℝ)| / (4 : ℝ)^j := by
    rw [abs_div, abs_of_pos hp]
  have hb1 : 1 ≤ |(z : ℝ) / (4 : ℝ)^j| := by
    rw [habs]
    exact (one_le_div hp).mpr hlo
  have hb4 : |(z : ℝ) / (4 : ℝ)^j| ≤ 4 := by
    rw [habs]
    apply (div_le_iff₀ hp).mpr
    rw [pow_succ] at hhi
    linarith
  have hgap := phase_gap hb1 hb4
  have hL : (0 : ℝ) < (2 : ℝ)^j := by positivity
  have hsqrt : Real.sqrt |(z : ℝ)| ≤ 2 * (2 : ℝ)^j := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [pow_succ] at hhi
    nlinarith [Real.sq_sqrt (abs_nonneg (z : ℝ)), dyadic_square j]
  refine ⟨j, hlo, hhi, ?_⟩
  have hm := mul_le_mul_of_nonneg_left hgap hL.le
  linarith

theorem central_scale_in_range {n : ℕ} (hn : 2 ≤ n) {z : ℤ} (hz : z ≠ 0)
    (hzn : |(z : ℝ)| ≤ 4 * (n : ℝ)^2) :
    ∃ j ∈ Finset.range (upperJ n + 1),
      Real.sqrt |(z : ℝ)| / 8 ≤ (2 : ℝ)^j * ‖phase ((z : ℝ) / (4 : ℝ)^j) - 1‖ := by
  obtain ⟨j, hlo, hhi, hgap⟩ := exists_central_scale z hz
  have hnPow : (n : ℝ) < (2 : ℝ)^(Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnsq : (n : ℝ)^2 < ((2 : ℝ)^(Nat.log 2 n + 1))^2 := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 n + 1)]
  have htop : |(z : ℝ)| < (4 : ℝ)^(upperJ n) := by
    have hd := dyadic_square (Nat.log 2 n + 1)
    have he : (4 : ℝ)^(upperJ n) = 4 * (4 : ℝ)^(Nat.log 2 n + 1) := by
      simp only [upperJ, show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, pow_succ]
      ring
    rw [he]
    nlinarith
  have hj : j < upperJ n := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp (hlo.trans_lt htop)
  exact ⟨j, Finset.mem_range.mpr (by omega), hgap⟩

#print axioms central_energy_bound
#print axioms upper_scale_count
#print axioms sourceEpsilon_le_two
#print axioms exists_central_scale
#print axioms central_scale_in_range

end
end RicciVerification.HilbertUpper
