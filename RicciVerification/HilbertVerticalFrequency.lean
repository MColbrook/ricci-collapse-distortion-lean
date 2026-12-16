module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The genuine scalar central-frequency weight

For every real frequency and every finite truncation, the actual weighted
sum of complex exponential differences is bounded by an absolute multiple
of the frequency. The tail uses Mathlib's checked inverse-square sum bound;
the small terms use its checked complex-exponential Lipschitz bound.
All reused material is under Apache-2.0 at the project's pinned revision.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators
open Finset

namespace RicciVerification.HilbertVertical

noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp_I_mul_ofReal]

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, mul_add, Complex.exp_add]

theorem phase_nat_mul (t : ℝ) (n : ℕ) : phase ((n : ℝ) * t) = (phase t)^n := by
  simp only [phase]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_phase_sub_one_le_two (t : ℝ) : ‖phase t - 1‖ ≤ 2 := by
  have h := norm_sub_le (phase t) (1 : ℂ)
  simpa only [norm_phase, norm_one, one_add_one_eq_two] using h

theorem norm_phase_sub_one_le_abs (t : ℝ) : ‖phase t - 1‖ ≤ |t| := by
  simpa only [phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t))

def modeTerm (t : ℝ) (k : ℕ) : ℝ :=
  ‖phase ((k : ℝ) * t) - 1‖^2 / (k : ℝ)^2

theorem modeTerm_nonneg (t : ℝ) (k : ℕ) : 0 ≤ modeTerm t k := by
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem modeTerm_le_frequency_sq (t : ℝ) {k : ℕ} (hk : 0 < k) : modeTerm t k ≤ t^2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h := norm_phase_sub_one_le_abs ((k : ℝ) * t)
  have hs := (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr h
  rw [sq_abs, mul_pow] at hs
  apply (div_le_iff₀ (sq_pos_of_pos hkR)).mpr
  nlinarith

theorem modeTerm_le_inverse_sq (t : ℝ) {k : ℕ} (hk : 0 < k) :
    modeTerm t k ≤ 4 / (k : ℝ)^2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply (div_le_div_iff₀ (sq_pos_of_pos hkR) (sq_pos_of_pos hkR)).mpr
  have h := norm_phase_sub_one_le_two ((k : ℝ) * t)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr h
  nlinarith

/-- The appendix's frequency-weight bound, for every actual finite truncation. -/
theorem frequency_weight_partial_bound (t : ℝ) (K : ℕ) :
    (∑ k ∈ Ioc 0 K, modeTerm t k) ≤ 9 * |t| := by
  by_cases ht : t = 0
  · subst t
    simp [modeTerm]
  have hδ : 0 < |t| := abs_pos.mpr ht
  let N : ℕ := ⌊|t|⁻¹⌋₊
  let M : ℕ := N + K
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNle : (N : ℝ) ≤ |t|⁻¹ := Nat.floor_le (inv_nonneg.mpr hδ.le)
  have hNlt : |t|⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNm : (N : ℝ) * |t| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hNle hδ.le
    rw [inv_mul_cancel₀ hδ.ne'] at h
    exact h
  have hNp : 1 ≤ ((N : ℝ) + 1) * |t| := by
    have h := mul_le_mul_of_nonneg_right hNlt.le hδ.le
    rw [inv_mul_cancel₀ hδ.ne'] at h
    exact h
  have hfirstcost : (N : ℝ) * t^2 ≤ |t| := by
    have h := mul_le_mul_of_nonneg_right hNm hδ.le
    nlinarith [sq_abs t]
  have htailcost : 4 * (2 / ((N : ℝ) + 1)) ≤ 8 * |t| := by
    have hden : 0 < (N : ℝ) + 1 := by positivity
    have hi : 2 / ((N : ℝ) + 1) ≤ 2 * |t| := by
      apply (div_le_iff₀ hden).mpr
      nlinarith
    linarith
  have hfirst : (∑ k ∈ Ioc 0 N, modeTerm t k) ≤ (N : ℝ) * t^2 := by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 N, t^2 := by
        apply sum_le_sum
        intro k hk
        exact modeTerm_le_frequency_sq t (mem_Ioc.mp hk).1
      _ = _ := by simp
  have htailset : Ioc N M = Ioo N (M + 1) := by
    ext k
    simp only [mem_Ioc, mem_Ioo]
    omega
  have htail : (∑ k ∈ Ioc N M, modeTerm t k) ≤ 4 * (2 / ((N : ℝ) + 1)) := by
    calc
      _ ≤ ∑ k ∈ Ioc N M, 4 / (k : ℝ)^2 := by
        apply sum_le_sum
        intro k hk
        exact modeTerm_le_inverse_sq t (by have h := (mem_Ioc.mp hk).1; omega)
      _ = 4 * ∑ k ∈ Ioo N (M + 1), ((k : ℝ)^2)⁻¹ := by
        rw [htailset, mul_sum]
        apply sum_congr rfl
        intro k _
        rw [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (M + 1)) (by norm_num)
  have hdis : Disjoint (Ioc 0 N) (Ioc N M) := by
    apply disjoint_left.mpr
    intro k hk hk'
    have h1 := (mem_Ioc.mp hk).2
    have h2 := (mem_Ioc.mp hk').1
    omega
  have hsets : Ioc 0 M = Ioc 0 N ∪ Ioc N M := by
    ext k
    simp only [mem_Ioc, mem_union]
    dsimp [M]
    omega
  have hsplit : (∑ k ∈ Ioc 0 M, modeTerm t k) =
      (∑ k ∈ Ioc 0 N, modeTerm t k) + (∑ k ∈ Ioc N M, modeTerm t k) := by
    rw [hsets, sum_union hdis]
  have hsub : Ioc 0 K ⊆ Ioc 0 M := by
    intro k hk
    simp only [mem_Ioc] at hk ⊢
    dsimp [M]
    omega
  have hmono : (∑ k ∈ Ioc 0 K, modeTerm t k) ≤ ∑ k ∈ Ioc 0 M, modeTerm t k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => modeTerm_nonneg t k)
  rw [hsplit] at hmono
  linarith

#print axioms frequency_weight_partial_bound

end
end RicciVerification.HilbertVertical
