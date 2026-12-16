module

public import RicciVerification.HilbertUpperEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative norm bounds for the constructed multiscale Hilbert map. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice
namespace RicciVerification.HilbertUpper
noncomputable section

theorem horizontal_square_dominates {m : ℕ} (g : Point m) :
    (∑ i, (g.x i : ℝ)^2) + (∑ i, (g.y i : ℝ)^2) ≤ (horizontalSize (realify g))^2 := by
  have hx0 : (0 : ℝ) ≤ ∑ i, (g.x i : ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy0 : (0 : ℝ) ≤ ∑ i, (g.y i : ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := Real.sq_sqrt hx0
  have hy := Real.sq_sqrt hy0
  change _ ≤ (Real.sqrt (∑ i, (g.x i : ℝ)^2) + Real.sqrt (∑ i, (g.y i : ℝ)^2))^2
  nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ i, (g.x i : ℝ)^2))
    (Real.sqrt_nonneg (∑ i, (g.y i : ℝ)^2))]

theorem scaled_packet_energy_le {m : ℕ} (hm : m ≤ 2) (h k : Point m) (j : ℕ) :
    (4 : ℝ)^j * ‖packet ((2 : ℝ)^j) h - packet ((2 : ℝ)^j) k‖^2 ≤
      8 * (horizontalSize (realify (h⁻¹ * k)))^2 + 2 * centralTerm (h⁻¹ * k).z j := by
  have hH : 0 ≤ horizontalSize (realify (h⁻¹ * k)) :=
    add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)
  have hp : (0 : ℝ) < (2 : ℝ)^j := by positivity
  have hw := packet_difference_upper hm hp h k
  rw [dyadic_square j] at hw
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ (2 : ℝ)^j *
      ‖packet ((2 : ℝ)^j) h - packet ((2 : ℝ)^j) k‖)
    (by positivity : 0 ≤ 2 * horizontalSize (realify (h⁻¹ * k)) +
      (2 : ℝ)^j * ‖phase (((h⁻¹ * k).z : ℝ) / (4 : ℝ)^j) - 1‖)).mpr hw
  have hf : ((2 : ℝ)^j * ‖packet ((2 : ℝ)^j) h - packet ((2 : ℝ)^j) k‖)^2 ≤
      8 * (horizontalSize (realify (h⁻¹ * k)))^2 +
        2 * ((2 : ℝ)^j * ‖phase (((h⁻¹ * k).z : ℝ) / (4 : ℝ)^j) - 1‖)^2 := by
    nlinarith [sq_nonneg (2 * horizontalSize (realify (h⁻¹ * k)) -
      (2 : ℝ)^j * ‖phase (((h⁻¹ * k).z : ℝ) / (4 : ℝ)^j) - 1‖)]
  simpa only [mul_pow, dyadic_square, centralTerm] using hf

theorem packet_energy_sum_le {m : ℕ} (hm : m ≤ 2) (n : ℕ) (h k : Point m) :
    (∑ j : Fin (upperJ n + 1), (4 : ℝ)^j.val *
      ‖packet ((2 : ℝ)^j.val) h - packet ((2 : ℝ)^j.val) k‖^2) ≤
      8 * (upperJ n + 1 : ℝ) * (horizontalSize (realify (h⁻¹ * k)))^2 + 32 * |((h⁻¹ * k).z : ℝ)| := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j (_ : j ∈ Finset.univ) => scaled_packet_energy_le hm h k (j : Fin (upperJ n + 1)).val)
  have hc : (∑ j : Fin (upperJ n + 1), centralTerm (h⁻¹ * k).z j.val) ≤ 16 * |((h⁻¹ * k).z : ℝ)| := by
    rw [← Finset.sum_range]
    exact central_energy_bound _ _
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one] at hs
  nlinarith

theorem upperMap_sq_bound {m n : ℕ} (hm : m ≤ 2) (hn : 2 ≤ n) (h k : Point m) :
    ‖upperMap n h - upperMap n k‖^2 ≤
      (1 + 64 * Real.log (n : ℝ)^((1 : ℝ)/2)) * (horizontalSize (realify (h⁻¹ * k)))^2 +
        32 * (sourceEpsilon n)^2 * |((h⁻¹ * k).z : ℝ)| := by
  have hs := packet_energy_sum_le hm n h k
  have hEs := mul_le_mul_of_nonneg_left hs (sq_nonneg (sourceEpsilon n))
  have hH := horizontal_square_dominates (h⁻¹ * k)
  have hJ : (sourceEpsilon n)^2 * (upperJ n + 1 : ℝ) ≤ 8 * Real.log (n : ℝ)^((1 : ℝ)/2) := by
    calc
      _ ≤ (sourceEpsilon n)^2 * (8 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (upper_scale_count hn) (sq_nonneg (sourceEpsilon n))
      _ = 8 * ((sourceEpsilon n)^2 * Real.log (n : ℝ)) := by ring
      _ = _ := by rw [source_epsilon_square_log hn]
  have hJH := mul_le_mul_of_nonneg_right hJ
    (show 0 ≤ 8 * (horizontalSize (realify (h⁻¹ * k)))^2 by positivity)
  rw [upperMap_norm_sq hn]
  nlinarith

theorem real_three_component_bound {D H V q : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hV : 0 ≤ V) (hq : 0 ≤ q)
    (hbound : D^2 ≤ (1 + 64 * q^2) * H^2 + 32 * V^2) :
    D ≤ 12 * (1 + q) * (H + V) := by
  have hA : 0 ≤ 8 * q * H := by positivity
  have hC : 0 ≤ 6 * V := by positivity
  have hs : D^2 ≤ (H + 8 * q * H + 6 * V)^2 := by
    nlinarith [mul_nonneg hH hA, mul_nonneg hH hC, mul_nonneg hA hC, sq_nonneg V]
  have hlin := (sq_le_sq₀ hD (by positivity : 0 ≤ H + 8 * q * H + 6 * V)).mp hs
  nlinarith [mul_nonneg hq hH, mul_nonneg hq hV]

theorem upperMap_profile_upper {m n : ℕ} (hm : m ≤ 2) (hn : 2 ≤ n) (h k : Point m) :
    ‖upperMap n h - upperMap n k‖ ≤ 12 * (1 + Real.log (n : ℝ)^((1 : ℝ)/4)) *
      (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) := by
  have hlog := log_nat_pos hn
  have hE := sourceEpsilon_pos hn
  have hH : 0 ≤ horizontalSize (realify (h⁻¹ * k)) :=
    add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)
  have hq : 0 ≤ Real.log (n : ℝ)^((1 : ℝ)/4) := Real.rpow_nonneg hlog.le _
  have hp : (Real.log (n : ℝ)^((1 : ℝ)/4))^2 = Real.log (n : ℝ)^((1 : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast hlog.le]
    norm_num
  have hv : (sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|)^2 =
      (sourceEpsilon n)^2 * |((h⁻¹ * k).z : ℝ)| := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  apply real_three_component_bound (norm_nonneg _) hH (by positivity) hq
  rw [hp, hv]
  simpa only [mul_assoc] using upperMap_sq_bound hm hn h k

#print axioms scaled_packet_energy_le
#print axioms upperMap_sq_bound
#print axioms upperMap_profile_upper

end
end RicciVerification.HilbertUpper
