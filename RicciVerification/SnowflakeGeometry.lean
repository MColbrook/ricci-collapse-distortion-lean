module

public import RicciVerification.HilbertNonembedding
public import RicciVerification.HilbertUpperDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit ambient aspect bounds for the actual source configurations.
These are quantitative inputs for the snowflake corollary; no distortion
or geometric estimate is assumed. The polynomial bound is deliberately
coarse and uniform in both permitted Heisenberg dimensions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace RicciVerification.HilbertVertical
noncomputable section
open RicciVerification.Lattice

theorem sourceA_le_twice_nat {n : ℕ} (hn : 2 ≤ n) : sourceA n ≤ 2 * (n : ℝ) := by
  have hl := log_nat_pos hn
  have hhalf := log_nat_ge_half hn
  have hinv : Real.log (n : ℝ)^(-(1 : ℝ)/8) ≤ 2 := by
    by_cases h1 : 1 ≤ Real.log (n : ℝ)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)).trans (by norm_num)
    · calc
        _ ≤ Real.log (n : ℝ)^(-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hl (le_of_not_ge h1) (by norm_num)
        _ = 1 / Real.log (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 2 := (div_le_iff₀ hl).mpr (by linarith)
  have he : sourceA n = (n : ℝ) * Real.log (n : ℝ)^(-(1 : ℝ)/8) := by
    unfold sourceA
    rw [show (-(1 : ℝ)/8) = -((1 : ℝ)/8) by ring, Real.rpow_neg hl.le, div_eq_mul_inv]
  rw [he]
  nlinarith

theorem wordBall_horizontalSize_le {m R : ℕ} (hm : m ≤ 2) {h : Point m}
    (hh : h ∈ wordBall m R) : horizontalSize (realify h) ≤ 4 * (R : ℝ) := by
  have hb := wordBall_coordinate_bounds hh
  have hx (j : Fin m) : |(h.x j : ℝ)| ≤ R := by exact_mod_cast hb.1 j
  have hy (j : Fin m) : |(h.y j : ℝ)| ≤ R := by exact_mod_cast hb.2.1 j
  have hsx := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
  have hsy := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hy j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsx hsy
  have hNx := euclideanSize_le_sum_abs (fun j => (h.x j : ℝ))
  have hNy := euclideanSize_le_sum_abs (fun j => (h.y j : ℝ))
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hmR (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
  change euclideanSize (fun j => (h.x j : ℝ)) + euclideanSize (fun j => (h.y j : ℝ)) ≤ _
  linarith

theorem relative_profile_le_twelve_nat {m n : ℕ} (hm : m ≤ 2) (hn : 2 ≤ n)
    {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)| ≤
      12 * (n : ℝ) := by
  have hg := wordBall_difference hh hk
  have hH := wordBall_horizontalSize_le hm hg
  have hZ := (wordBall_coordinate_bounds hg).2.2
  have hZR : |((h⁻¹ * k).z : ℝ)| ≤ (2 * (n : ℝ))^2 := by exact_mod_cast hZ
  have hsqrt := Real.sqrt_le_sqrt hZR
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * (n : ℝ))] at hsqrt
  have hE := HilbertUpper.sourceEpsilon_le_two hn
  have hE0 := sourceEpsilon_pos hn
  have hmul := mul_le_mul hE hsqrt (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hH
  linarith

theorem orbitDistance_le_polynomial {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    orbitDistance p n h k ≤ 192 * (n : ℝ)^2 := by
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> omega
  have hbd := (source_lemma_3_2_pair hp hm hn hh hk).2
  have hprof := relative_profile_le_twelve_nat hm2 hn hh hk
  have hA := sourceA_pos hn
  have hAupper := sourceA_le_twice_nat hn
  change orbitDistance p n h k / sourceA n ≤ _ at hbd
  have hscaled := (div_le_iff₀ hA).mp hbd
  have hmid := mul_le_mul_of_nonneg_left hprof (by positivity : 0 ≤ 8 * sourceA n)
  have htop := mul_le_mul_of_nonneg_left hAupper (by positivity : 0 ≤ 96 * (n : ℝ))
  nlinarith

theorem orbitDistance_ge_fixed {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) (hne : h ≠ k) :
    (1 : ℝ)/30000 ≤ orbitDistance p n h k := by
  have hsep := orbitDistance_separation hp hm hn hh hk hne
  have hroot : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  linarith

end
end RicciVerification.HilbertVertical
