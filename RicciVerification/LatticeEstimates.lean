module

public import RicciVerification.LatticeBalls
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform finite-scale estimates for the actual integer word balls.
All logarithmic comparisons are proved from the source functions at finite
arguments. Mathlib's kernel-checked real-power, logarithm and finite-sum
inequalities are reused under Apache-2.0 at the project's pinned revision. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace RicciVerification.Lattice

noncomputable section

open Cartesian Cartesian.Orbit

/-- Euclidean length, exactly the convention in the source's `H(x,y)`. -/
def euclideanSize {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (∑ j, (x j)^2)

def horizontalSize {m : ℕ} (h : HeisenbergPoint m) : ℝ :=
  euclideanSize h.x + euclideanSize h.y

theorem euclideanSize_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ euclideanSize x :=
  Real.sqrt_nonneg _

theorem abs_le_euclideanSize {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    |x j| ≤ euclideanSize x := by
  have hs : (x j)^2 ≤ ∑ i, (x i)^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  have hp : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hr := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (∑ i, (x i)^2)
  dsimp [euclideanSize]
  nlinarith [sq_abs (x j), abs_nonneg (x j)]

theorem euclideanSize_le_sum_abs {m : ℕ} (x : Fin m → ℝ) :
    euclideanSize x ≤ ∑ j, |x j| := by
  have hp : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j : Fin m => |x j|) (fun i _ => abs_nonneg (x i))
  simp only [sq_abs] at hs
  have hr := Real.sq_sqrt hp
  have hn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (x i))
  dsimp [euclideanSize]
  nlinarith [Real.sqrt_nonneg (∑ i, (x i)^2)]

theorem sum_abs_le_card_euclideanSize {m : ℕ} (x : Fin m → ℝ) :
    (∑ j, |x j|) ≤ (m : ℝ) * euclideanSize x := by
  calc
    _ ≤ ∑ _j : Fin m, euclideanSize x :=
      Finset.sum_le_sum fun j _ => abs_le_euclideanSize x j
    _ = _ := by simp

def sourceA (n : ℕ) : ℝ := (n : ℝ) / Real.log (n : ℝ) ^ ((1 : ℝ) / 8)
def sourceEpsilon (n : ℕ) : ℝ := Real.log (n : ℝ) ^ (-(1 : ℝ) / 4)

theorem log_nat_ge_half {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
  norm_num at ht
  linarith

theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
  linarith [log_nat_ge_half hn]

theorem sourceA_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sourceA n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact div_pos hnR (Real.rpow_pos_of_pos (log_nat_pos hn) _)

theorem sourceEpsilon_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sourceEpsilon n :=
  Real.rpow_pos_of_pos (log_nat_pos hn) _

/-- The source logarithm is comparable to `log n` over every dilated nonzero
coordinate that can occur in a word difference of length at most `2n`. -/
theorem paperL_on_lattice_range {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hlo : (n : ℝ) ≤ s) (hhi : s ≤ 2 * (n : ℝ)^2) :
    Real.log (n : ℝ) ≤ paperL s ∧ paperL s ≤ 256 * Real.log (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hUlo : (n : ℝ) ≤ paperU s := by dsimp [paperU]; nlinarith
  have hlow := Real.log_le_log hn0 hUlo
  have hn2 : (4 : ℝ) ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hn4 : (1 : ℝ) ≤ (n : ℝ)^4 := by nlinarith [sq_nonneg ((n : ℝ)^2 - 1)]
  have hs2 : s^2 ≤ (2 * (n : ℝ)^2)^2 :=
    (sq_le_sq₀ hs0 (by positivity)).mpr hhi
  have hUhi : paperU s ≤ 5 * (n : ℝ)^4 := by dsimp [paperU]; nlinarith
  have hhigh := Real.log_le_log (paperU_pos s) hUhi
  rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (pow_ne_zero 4 hn0.ne'),
    Real.log_pow] at hhigh
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  have hlog := log_nat_ge_half hn
  constructor
  · dsimp [paperL]
    linarith
  · dsimp [paperL]
    norm_num at hhigh h5
    linarith

theorem negative_power_on_lattice_range {n : ℕ} (hn : 2 ≤ n) {s e : ℝ}
    (hlo : (n : ℝ) ≤ s) (hhi : s ≤ 2 * (n : ℝ)^2)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Real.log (n : ℝ) ^ (-e) ≤ 256 * paperL s ^ (-e) ∧
      paperL s ^ (-e) ≤ Real.log (n : ℝ) ^ (-e) := by
  have hL := paperL_on_lattice_range hn hlo hhi
  have hlog0 := log_nat_pos hn
  have hpow := Real.rpow_le_rpow (paperL_pos s).le hL.2 he0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 256) hlog0.le] at hpow
  have h256 := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 256) he1
  have hlogpow := Real.rpow_pos_of_pos hlog0 e
  have hLpow := Real.rpow_pos_of_pos (paperL_pos s) e
  have htotal : paperL s ^ e ≤ 256 * Real.log (n : ℝ) ^ e :=
    hpow.trans (mul_le_mul_of_nonneg_right h256 hlogpow.le)
  constructor
  · rw [Real.rpow_neg hlog0.le, Real.rpow_neg (paperL_pos s).le]
    have hdiv : 1 / Real.log (n : ℝ)^e ≤ 256 / paperL s^e := by
      apply (div_le_div_iff₀ hlogpow hLpow).mpr
      simpa only [one_mul] using htotal
    simpa only [one_div, div_eq_mul_inv, one_mul] using hdiv
  · exact Real.rpow_le_rpow_of_nonpos hlog0 hL.1 (neg_nonpos.mpr he0)

theorem sourceA_eq_negative_power {n : ℕ} (hn : 2 ≤ n) :
    sourceA n = (n : ℝ) * Real.log (n : ℝ)^(-(1 : ℝ)/8) := by
  rw [sourceA, neg_div, Real.rpow_neg (log_nat_pos hn).le]
  exact div_eq_mul_inv _ _

theorem sourceA_mul_epsilon {n : ℕ} (hn : 2 ≤ n) :
    sourceA n * sourceEpsilon n = (n : ℝ) * Real.log (n : ℝ)^(-(3 : ℝ)/8) := by
  have hpow := Real.rpow_add (log_nat_pos hn) (-(1 : ℝ)/8) (-(1 : ℝ)/4)
  norm_num at hpow
  rw [sourceA_eq_negative_power hn, sourceEpsilon, mul_assoc]
  simpa only [neg_div] using congrArg (fun v : ℝ => (n : ℝ) * v) hpow.symm

#print axioms paperL_on_lattice_range
#print axioms negative_power_on_lattice_range

end
end RicciVerification.Lattice
