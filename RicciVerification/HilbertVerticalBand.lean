module

public import RicciVerification.HilbertVerticalFrequency
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Genuine finite-scale selection of a central-frequency commutator.
The phase gap is proved from Mathlib's sine Taylor lower bound. No spectral
projection, spectral gap or Poincare inequality is assumed. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.HilbertVertical

noncomputable section

theorem phase_gap {s : ℝ} (h1 : 1 ≤ |s|) (h4 : |s| ≤ 4) :
    (1 : ℝ) / 4 ≤ ‖phase s - 1‖ := by
  have hx0 : 0 < |s| / 2 := by linarith
  have hx2 : |s| / 2 ≤ 2 := by linarith
  have hsq : (|s| / 2)^2 ≤ (2 : ℝ)^2 :=
    (sq_le_sq₀ hx0.le (by norm_num)).mpr hx2
  have hcube := mul_le_mul_of_nonneg_right hsq hx0.le
  have hsin := Real.sin_gt_sub_cube hx0
  have habs : |Real.sin (s / 2)| = |Real.sin (|s| / 2)| := by
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg (lt_of_not_ge hs), neg_div, Real.sin_neg, abs_neg]
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs]
  have ha := le_abs_self (Real.sin (|s| / 2))
  nlinarith

/-- The source's choice of horizontal side length, with its exact two-sided
frequency range. The result holds throughout `0<δ≤4`. -/
theorem exists_square_band {δ : ℝ} (hδ : 0 < δ) (h4 : δ ≤ 4) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 ≤ (n : ℝ)^2 * δ ∧ (n : ℝ)^2 * δ ≤ 4 := by
  by_cases h1 : 1 ≤ δ
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · simpa using h1
    · simpa using h4
  · have hδ1 : δ ≤ 1 := (lt_of_not_ge h1).le
    have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hs1 : Real.sqrt δ ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ1
    let x := (Real.sqrt δ)⁻¹
    have hx0 : 0 < x := inv_pos.mpr hs
    have hx1 : 1 ≤ x := by
      have h := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hs.le)
      simpa only [inv_mul_cancel₀ hs.ne', mul_one] using h
    have hxδ : x^2 * δ = 1 := by
      dsimp [x]
      field_simp [hs.ne']
      exact (Real.sq_sqrt hδ.le).symm
    let n : ℕ := ⌈x⌉₊
    have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
    have hnx : (n : ℝ) ≤ 2 * x := by
      have h := Nat.ceil_lt_add_one hx0.le
      change (n : ℝ) < x + 1 at h
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : 1 ≤ n := by exact_mod_cast hx1.trans hxn
    have hlo := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hx0.le hn0).mpr hxn) hδ.le
    have hhi := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hn0 (by positivity)).mpr hnx) hδ.le
    refine ⟨n, hn1, ?_, ?_⟩ <;> nlinarith

#print axioms phase_gap
#print axioms exists_square_band

end
end RicciVerification.HilbertVertical
