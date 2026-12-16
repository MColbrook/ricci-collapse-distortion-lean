module

public import RicciVerification.HilbertUpperMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Genuine finite `ℓ^s` estimates for the constructed Gaussian packets. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice
namespace RicciVerification.HilbertUpper
noncomputable section

def horizontalSlots (s : ℝ≥0∞) {m : ℕ} (n : ℕ) (g : Point m) :
    PiLp s (fun _ : UpperSlots m n => ℝ) := WithLp.toLp s fun i => match i with
  | Sum.inl j => |(g.x j : ℝ)|
  | Sum.inr (Sum.inl j) => |(g.y j : ℝ)|
  | Sum.inr (Sum.inr _) => 0

def packetSlots (s : ℝ≥0∞) (m n : ℕ) (c : Fin (upperJ n + 1) → ℝ) :
    PiLp s (fun _ : UpperSlots m n => ℝ) := WithLp.toLp s fun i => match i with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr j) => c j

theorem norm_packetSlots {s : ℝ≥0∞} (hs : 0 < s.toReal) (m n : ℕ)
    (c : Fin (upperJ n + 1) → ℝ) :
    ‖packetSlots s m n c‖ = ‖WithLp.toLp s c‖ := by
  simp [PiLp.norm_eq_sum hs, Fintype.sum_sum_type, packetSlots, Real.zero_rpow hs.ne']

theorem norm_horizontalSlots {s : ℝ≥0∞} [Fact (1 ≤ s)] {m : ℕ}
    (hm : m ≤ 2) (n : ℕ) (g : Point m) :
    ‖horizontalSlots s n g‖ ≤ 2 * horizontalSize (realify g) := by
  have hu := PiLp.norm_le_sum_norm (horizontalSlots s n g)
  simp only [Fintype.sum_sum_type, horizontalSlots, PiLp.toLp_apply, Real.norm_eq_abs,
    abs_abs, abs_zero, Finset.sum_const_zero, add_zero] at hu
  change ‖horizontalSlots s n g‖ ≤ (∑ j, |(g.x j : ℝ)|) + (∑ j, |(g.y j : ℝ)|) at hu
  have hx := sum_abs_le_card_euclideanSize (fun i => (g.x i : ℝ))
  have hy := sum_abs_le_card_euclideanSize (fun i => (g.y i : ℝ))
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hX0 := euclideanSize_nonneg (fun i => (g.x i : ℝ))
  have hY0 := euclideanSize_nonneg (fun i => (g.y i : ℝ))
  have hmx := mul_le_mul_of_nonneg_right hmR hX0
  have hmy := mul_le_mul_of_nonneg_right hmR hY0
  change _ ≤ 2 * (euclideanSize (fun i => (g.x i : ℝ)) + euclideanSize (fun i => (g.y i : ℝ)))
  linarith

theorem norm_packetSlots_const {s : ℝ≥0∞} (hs : 0 < s.toReal) (m n : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖packetSlots s m n (fun _ => c)‖ = (upperJ n + 1 : ℝ)^(1 / s.toReal) * c := by
  rw [norm_packetSlots hs, PiLp.norm_eq_sum hs]
  simp only [PiLp.toLp_apply, Real.norm_of_nonneg hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc _), ← Real.rpow_mul hc,
    mul_one_div_cancel hs.ne', Real.rpow_one]

def centralScale (z : ℤ) (j : ℕ) : ℝ :=
  (2 : ℝ)^j * ‖phase ((z : ℝ) / (4 : ℝ)^j) - 1‖

theorem norm_centralScale {s : ℝ≥0∞} (hs : 2 ≤ s) (n : ℕ) (z : ℤ) :
    ‖WithLp.toLp s (fun j : Fin (upperJ n + 1) => centralScale z j.val)‖ ≤ 4 * Real.sqrt |(z : ℝ)| := by
  have hm := finite_norm_le_l2 hs (fun j : Fin (upperJ n + 1) => centralScale z j.val)
  have hsq : ‖WithLp.toLp 2 (fun j : Fin (upperJ n + 1) => centralScale z j.val)‖^2 ≤ 16 * |(z : ℝ)| := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, centralScale, mul_pow, dyadic_square]
    change (∑ j : Fin (upperJ n + 1), centralTerm z j.val) ≤ 16 * |(z : ℝ)|
    rw [← Finset.sum_range]
    exact central_energy_bound z (upperJ n)
  have hb : ‖WithLp.toLp 2 (fun j : Fin (upperJ n + 1) => centralScale z j.val)‖ ≤ 4 * Real.sqrt |(z : ℝ)| := by
    nlinarith [Real.sq_sqrt (abs_nonneg (z : ℝ)), Real.sqrt_nonneg |(z : ℝ)|,
      norm_nonneg (WithLp.toLp 2 (fun j : Fin (upperJ n + 1) => centralScale z j.val))]
  exact hm.trans hb

theorem mixedMap_profile_upper {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs : 2 ≤ s) (hsTop : s ≠ ∞) {m n : ℕ} (hm : m ≤ 2) (hn : 2 ≤ n)
    (h k : Point m) :
    ‖mixedMap s n h - mixedMap s n k‖ ≤
      4 * (1 + sourceEpsilon n * (upperJ n + 1 : ℝ)^(1 / s.toReal)) *
        (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) := by
  have hs0 : 0 < s.toReal := ENNReal.toReal_pos (by exact (lt_of_lt_of_le (by norm_num) hs).ne') hsTop
  let g := h⁻¹ * k
  let H := horizontalSize (realify g)
  let U := horizontalSlots s n g
  let V := packetSlots s m n (fun _ => sourceEpsilon n * 2 * H)
  let W := packetSlots s m n (fun j => sourceEpsilon n * centralScale g.z j.val)
  have hH : 0 ≤ H := add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)
  have hE := sourceEpsilon_pos hn
  have hdom : ‖mixedMap s n h - mixedMap s n k‖ ≤ ‖U + V + W‖ := by
    apply PiLp.norm_mono
    intro i
    rcases i with j | (j | j)
    · rw [mixedMap_slot_norm, upperMap_x_diff_norm]
      simp [U, V, W, horizontalSlots, packetSlots, g]
    · rw [mixedMap_slot_norm, upperMap_y_diff_norm]
      simp [U, V, W, horizontalSlots, packetSlots, g]
    · have hp := packet_difference_upper hm (pow_pos (by norm_num : (0 : ℝ) < 2) j.val) h k
      rw [dyadic_square j.val] at hp
      have he := mul_le_mul_of_nonneg_left hp hE.le
      simp only [PiLp.add_apply, U, V, W, horizontalSlots, packetSlots, PiLp.toLp_apply,
        zero_add, mixedMap_slot_norm, upperMap_packet_diff_norm hn]
      rw [Real.norm_of_nonneg (by dsimp [centralScale]; positivity)]
      change _ ≤ sourceEpsilon n * 2 * H + sourceEpsilon n * centralScale g.z j.val
      dsimp [g, H, centralScale] at *
      nlinarith
  have hU : ‖U‖ ≤ 2 * H := norm_horizontalSlots hm n g
  have hV : ‖V‖ = (upperJ n + 1 : ℝ)^(1 / s.toReal) * (sourceEpsilon n * 2 * H) :=
    norm_packetSlots_const hs0 m n (by positivity)
  have hWeq : W = sourceEpsilon n • packetSlots s m n (fun j => centralScale g.z j.val) := by
    ext i
    rcases i with j | (j | j) <;> simp [W, packetSlots]
  have hW : ‖W‖ ≤ sourceEpsilon n * (4 * Real.sqrt |(g.z : ℝ)|) := by
    rw [hWeq, norm_smul, Real.norm_of_nonneg hE.le, norm_packetSlots hs0]
    exact mul_le_mul_of_nonneg_left (norm_centralScale hs n g.z) hE.le
  have hsum := hdom.trans ((norm_add_le (U + V) W).trans
    (add_le_add (norm_add_le U V) (le_refl ‖W‖)))
  have hN : 0 ≤ (upperJ n + 1 : ℝ)^(1 / s.toReal) := Real.rpow_nonneg (by positivity) _
  have hT : 0 ≤ sourceEpsilon n * (upperJ n + 1 : ℝ)^(1 / s.toReal) := mul_nonneg hE.le hN
  have hZ : 0 ≤ sourceEpsilon n * Real.sqrt |(g.z : ℝ)| := mul_nonneg hE.le (Real.sqrt_nonneg _)
  change _ ≤ 4 * (1 + sourceEpsilon n * (upperJ n + 1 : ℝ)^(1 / s.toReal)) *
    (H + sourceEpsilon n * Real.sqrt |(g.z : ℝ)|)
  nlinarith [mul_nonneg hT hH, mul_nonneg hT hZ]

#print axioms norm_horizontalSlots
#print axioms norm_centralScale
#print axioms mixedMap_profile_upper

end
end RicciVerification.HilbertUpper
