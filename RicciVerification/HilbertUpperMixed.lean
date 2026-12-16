module

public import RicciVerification.HilbertUpperEmbedding
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite `ℓ^s` sum of the actual checked Hilbert Gaussian packet
components. Each finite component image can subsequently be placed
isometrically in real `L^s` by the pinned Tau Ceti Gaussian embedding.
This retains the source's sharp scale count for every finite `s≥2`.
The reused finite-product norm comparisons are due to the Tau Ceti
contributors (Apache-2.0), pinned revision c7c4564a2d2b8569c6b0b754ab2de02515355909. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice
namespace RicciVerification.HilbertUpper
noncomputable section

abbrev MixedTarget (s : ℝ≥0∞) (m n : ℕ) := PiLp s (UpperFiber m n)

def mixedMap (s : ℝ≥0∞) {m : ℕ} (n : ℕ) (h : Point m) : MixedTarget s m n :=
  WithLp.toLp s (WithLp.ofLp (upperMap n h))

@[simp] theorem mixedMap_apply (s : ℝ≥0∞) {m : ℕ} (n : ℕ) (h : Point m) (i : UpperSlots m n) :
    mixedMap s n h i = upperMap n h i := rfl

theorem mixedMap_slot_norm (s : ℝ≥0∞) [Fact (1 ≤ s)] {m : ℕ}
    (n : ℕ) (h k : Point m) (i : UpperSlots m n) :
    ‖(mixedMap s n h - mixedMap s n k) i‖ = ‖(upperMap n h - upperMap n k) i‖ := rfl

theorem mixedMap_packet_control (s : ℝ≥0∞) [Fact (1 ≤ s)] {m n : ℕ}
    (hn : 2 ≤ n) (h k : Point m) (j : Fin (upperJ n + 1)) :
    sourceEpsilon n * (2 : ℝ)^j.val * ‖packet ((2 : ℝ)^j.val) h - packet ((2 : ℝ)^j.val) k‖ ≤
      ‖mixedMap s n h - mixedMap s n k‖ := by
  have hb := PiLp.norm_apply_le (mixedMap s n h - mixedMap s n k) (Sum.inr (Sum.inr j))
  simpa only [mixedMap_slot_norm, upperMap_packet_diff_norm hn] using hb

theorem mixedMap_horizontal_control (s : ℝ≥0∞) [Fact (1 ≤ s)] {m : ℕ}
    (hm : m ≤ 2) (n : ℕ) (h k : Point m) :
    horizontalSize (realify (h⁻¹ * k)) ≤ 4 * ‖mixedMap s n h - mixedMap s n k‖ := by
  have hx (j : Fin m) : |((h⁻¹ * k).x j : ℝ)| ≤ ‖mixedMap s n h - mixedMap s n k‖ := by
    rw [← upperMap_x_diff_norm n h k j, ← mixedMap_slot_norm s n h k]
    exact PiLp.norm_apply_le _ _
  have hy (j : Fin m) : |((h⁻¹ * k).y j : ℝ)| ≤ ‖mixedMap s n h - mixedMap s n k‖ := by
    rw [← upperMap_y_diff_norm n h k j, ← mixedMap_slot_norm s n h k]
    exact PiLp.norm_apply_le _ _
  have hsx := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
  have hsy := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hy j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsx hsy
  have hEx := euclideanSize_le_sum_abs (fun j => ((h⁻¹ * k).x j : ℝ))
  have hEy := euclideanSize_le_sum_abs (fun j => ((h⁻¹ * k).y j : ℝ))
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hscaled := mul_le_mul_of_nonneg_right hmR (norm_nonneg (mixedMap s n h - mixedMap s n k))
  change euclideanSize (fun j => ((h⁻¹ * k).x j : ℝ)) +
    euclideanSize (fun j => ((h⁻¹ * k).y j : ℝ)) ≤ _
  nlinarith

theorem mixedMap_profile_lower (s : ℝ≥0∞) [Fact (1 ≤ s)] {m n : ℕ} (hm : m ≤ 2) (hn : 2 ≤ n)
    (h k : Point m) (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)| ≤
      140 * ‖mixedMap s n h - mixedMap s n k‖ := by
  have hH := mixedMap_horizontal_control s hm n h k
  have hH0 : 0 ≤ horizontalSize (realify (h⁻¹ * k)) :=
    add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)
  have hE := sourceEpsilon_pos hn
  by_cases hz : (h⁻¹ * k).z = 0
  · simp only [hz, Int.cast_zero, abs_zero, Real.sqrt_zero, mul_zero, add_zero]
    nlinarith [norm_nonneg (mixedMap s n h - mixedMap s n k)]
  · have hb := wordBall_coordinate_bounds (wordBall_difference hh hk)
    have hzInt : |(h⁻¹ * k).z| ≤ 4 * (n : ℤ)^2 := by
      have ht := hb.2.2
      norm_num only [Nat.cast_mul, Nat.cast_ofNat] at ht
      nlinarith
    have hzn : |((h⁻¹ * k).z : ℝ)| ≤ 4 * (n : ℝ)^2 := by exact_mod_cast hzInt
    obtain ⟨j, hj, hgap⟩ := central_scale_in_range hn hz hzn
    let jj : Fin (upperJ n + 1) := ⟨j, Finset.mem_range.mp hj⟩
    have hp := mixedMap_packet_control s hn h k jj
    have hc := packet_difference_central_control hm (pow_pos (by norm_num : (0 : ℝ) < 2) j) h k
    rw [dyadic_square j] at hc
    have hgp := mul_le_mul_of_nonneg_left hgap hE.le
    have hcp := mul_le_mul_of_nonneg_left hc hE.le
    have heH := mul_le_mul_of_nonneg_right (sourceEpsilon_le_two hn) hH0
    change sourceEpsilon n * (2 : ℝ)^j * ‖packet ((2 : ℝ)^j) h - packet ((2 : ℝ)^j) k‖ ≤ _ at hp
    nlinarith


theorem finite_norm_le_l2 {ι : Type*} [Fintype ι] {s : ℝ≥0∞}
    (hs : 2 ≤ s) (c : ι → ℝ) :
    ‖WithLp.toLp s c‖ ≤ ‖WithLp.toLp 2 c‖ := by
  let f : lp (fun _ : ι => ℝ) 2 := Equiv.lpPiLp.symm (WithLp.toLp 2 c)
  let g : lp (fun _ : ι => ℝ) s := Equiv.lpPiLp.symm (WithLp.toLp s c)
  have hb := lp.norm_le_norm_of_exponent_le (p := 2) (q := s)
    (by norm_num) hs (f := f) (g := g) (fun i => le_rfl)
  rw [← equiv_lpPiLp_norm g, ← equiv_lpPiLp_norm f] at hb
  simpa only [g, f, Equiv.apply_symm_apply] using hb

#print axioms mixedMap_profile_lower
#print axioms finite_norm_le_l2

end
end RicciVerification.HilbertUpper
