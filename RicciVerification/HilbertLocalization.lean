module

public import RicciVerification.HilbertVerticalHilbert
public import RicciVerification.LatticeCounting
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual finite localization on the source word balls

The cutoff is the average of the indicators of the actual balls of radii
`11*R,...,20*R-1`. Its edge estimate follows by shifting this finite sum
by one radius. Thus no word metric, cutoff, or Poincare estimate is assumed.
The localization agrees with the given map on the central pairs used in
the appendix. Mathlib's finite sums and finitely supported functions are
reused under Apache-2.0 at the pinned revision.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace RicciVerification.HilbertVertical

noncomputable section

open Lattice

def ballIndicator {m : ℕ} (r : ℕ) (h : Point m) : ℝ := by
  classical
  exact if h ∈ wordBall m r then 1 else 0

theorem ballIndicator_nonneg {m : ℕ} (r : ℕ) (h : Point m) : 0 ≤ ballIndicator r h := by
  classical
  unfold ballIndicator
  split_ifs <;> norm_num

theorem ballIndicator_le_one {m : ℕ} (r : ℕ) (h : Point m) : ballIndicator r h ≤ 1 := by
  classical
  unfold ballIndicator
  split_ifs <;> norm_num

theorem ballIndicator_eq_one {m r : ℕ} {h : Point m} (hh : h ∈ wordBall m r) :
    ballIndicator r h = 1 := by simp [ballIndicator, hh]

theorem ballIndicator_eq_zero {m r : ℕ} {h : Point m} (hh : h ∉ wordBall m r) :
    ballIndicator r h = 0 := by simp [ballIndicator, hh]

theorem letter_mem_wordBall {m : ℕ} (s : Letter m) : s.value ∈ wordBall m 1 := by
  exact ⟨[s], by simp, by simp⟩

theorem ballIndicator_step_le {m : ℕ} (s : Point m) (hs : s ∈ wordBall m 1)
    (h : Point m) (r : ℕ) : ballIndicator r (h * s) ≤ ballIndicator (r + 1) h := by
  classical
  by_cases hh : h * s ∈ wordBall m r
  · have hb : h ∈ wordBall m (r + 1) := by
      simpa only [mul_inv_cancel_right] using mul_mem_wordBall hh (inv_mem_wordBall hs)
    simp [ballIndicator, hh, hb]
  · rw [ballIndicator_eq_zero hh]
    exact ballIndicator_nonneg _ _

theorem ballIndicator_step_reverse_le {m : ℕ} (s : Point m) (hs : s ∈ wordBall m 1)
    (h : Point m) (r : ℕ) : ballIndicator r h ≤ ballIndicator (r + 1) (h * s) := by
  classical
  by_cases hh : h ∈ wordBall m r
  · have hb := mul_mem_wordBall hh hs
    simp [ballIndicator, hh, hb]
  · rw [ballIndicator_eq_zero hh]
    exact ballIndicator_nonneg _ _

def cutoffNumerator {m : ℕ} (R : ℕ) (h : Point m) : ℝ :=
  ∑ r ∈ Finset.Ico (11 * R) (20 * R), ballIndicator r h

def cutoff {m : ℕ} (R : ℕ) (h : Point m) : ℝ :=
  cutoffNumerator R h / (9 * (R : ℝ))

theorem cutoffNumerator_nonneg {m : ℕ} (R : ℕ) (h : Point m) :
    0 ≤ cutoffNumerator R h := Finset.sum_nonneg fun _ _ => ballIndicator_nonneg _ _

theorem cutoffNumerator_le {m : ℕ} (R : ℕ) (h : Point m) :
    cutoffNumerator R h ≤ 9 * (R : ℝ) := by
  classical
  have hsub : 20 * R - 11 * R = 9 * R := by omega
  calc
    _ ≤ ∑ _r ∈ Finset.Ico (11 * R) (20 * R), (1 : ℝ) :=
      Finset.sum_le_sum fun r _ => ballIndicator_le_one r h
    _ = _ := by simp [hsub, Nat.card_Ico]

theorem cutoff_nonneg {m : ℕ} (R : ℕ) (h : Point m) : 0 ≤ cutoff R h :=
  div_nonneg (cutoffNumerator_nonneg R h) (by positivity)

theorem cutoff_le_one {m : ℕ} {R : ℕ} (hR : 1 ≤ R) (h : Point m) : cutoff R h ≤ 1 := by
  have hd : 0 < 9 * (R : ℝ) := by exact_mod_cast (show 0 < 9 * R by omega)
  exact (div_le_one hd).2 (cutoffNumerator_le R h)

theorem cutoff_eq_one {m R : ℕ} (hR : 1 ≤ R) {h : Point m}
    (hh : h ∈ wordBall m (11 * R)) : cutoff R h = 1 := by
  classical
  have he : cutoffNumerator R h = ∑ _r ∈ Finset.Ico (11 * R) (20 * R), (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact ballIndicator_eq_one (wordBall_mono (Finset.mem_Ico.mp hr).1 hh)
  have hsub : 20 * R - 11 * R = 9 * R := by omega
  have hd : (9 * (R : ℝ)) ≠ 0 := by positivity
  simp [cutoff, he, Nat.card_Ico, hsub, hd]

theorem cutoff_eq_zero {m R : ℕ} {h : Point m} (hh : h ∉ wordBall m (20 * R)) :
    cutoff R h = 0 := by
  classical
  have he : cutoffNumerator R h = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply ballIndicator_eq_zero
    intro hb
    exact hh (wordBall_mono (Nat.le_of_lt (Finset.mem_Ico.mp hr).2) hb)
  simp [cutoff, he]

theorem sum_Ico_succ_le_add_one {a b : ℕ} (hab : a < b) (u : ℕ → ℝ)
    (ha : 0 ≤ u a) (hb : u b ≤ 1) :
    (∑ r ∈ Finset.Ico a b, u (r + 1)) ≤ (∑ r ∈ Finset.Ico a b, u r) + 1 := by
  rw [Finset.sum_Ico_add']
  rw [Finset.sum_Ico_succ_top (show a + 1 ≤ b by omega)]
  have he := Finset.sum_eq_sum_Ico_succ_bot hab u
  linarith

theorem cutoffNumerator_step_le {m : ℕ} {R : ℕ} (hR : 1 ≤ R)
    (s : Point m) (hs : s ∈ wordBall m 1) (h : Point m) :
    cutoffNumerator R (h * s) ≤ cutoffNumerator R h + 1 := by
  calc
    _ ≤ ∑ r ∈ Finset.Ico (11 * R) (20 * R), ballIndicator (r + 1) h :=
      Finset.sum_le_sum fun r _ => ballIndicator_step_le s hs h r
    _ ≤ _ := sum_Ico_succ_le_add_one (by omega) (fun r => ballIndicator r h)
      (ballIndicator_nonneg _ _) (ballIndicator_le_one _ _)

theorem cutoffNumerator_step_reverse_le {m : ℕ} {R : ℕ} (hR : 1 ≤ R)
    (s : Point m) (hs : s ∈ wordBall m 1) (h : Point m) :
    cutoffNumerator R h ≤ cutoffNumerator R (h * s) + 1 := by
  calc
    _ ≤ ∑ r ∈ Finset.Ico (11 * R) (20 * R), ballIndicator (r + 1) (h * s) :=
      Finset.sum_le_sum fun r _ => ballIndicator_step_reverse_le s hs h r
    _ ≤ _ := sum_Ico_succ_le_add_one (by omega) (fun r => ballIndicator r (h * s))
      (ballIndicator_nonneg _ _) (ballIndicator_le_one _ _)

theorem cutoff_step_abs_le {m : ℕ} {R : ℕ} (hR : 1 ≤ R)
    (s : Point m) (hs : s ∈ wordBall m 1) (h : Point m) :
    |cutoff R (h * s) - cutoff R h| ≤ 1 / (9 * (R : ℝ)) := by
  have hd : 0 < 9 * (R : ℝ) := by positivity
  have hb : |cutoffNumerator R (h * s) - cutoffNumerator R h| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [cutoffNumerator_step_le hR s hs h,
      cutoffNumerator_step_reverse_le hR s hs h]
  simpa only [cutoff, ← sub_div, abs_div, abs_of_pos hd] using
    (div_le_div_iff_of_pos_right hd).2 hb

def ballFinset (m R : ℕ) : Finset (Point m) := (wordBall_finite m R).toFinset

@[simp] theorem mem_ballFinset {m R : ℕ} {h : Point m} :
    h ∈ ballFinset m R ↔ h ∈ wordBall m R := Set.Finite.mem_toFinset _

@[simp] theorem ballFinset_card (m R : ℕ) : (ballFinset m R).card = wordBallCard m R :=
  (Nat.card_eq_card_finite_toFinset (wordBall_finite m R)).symm

def localized {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (R : ℕ) (F : Point m → H) : Point m →₀ H :=
  Finsupp.onFinset (ballFinset m (20 * R)) (fun h => cutoff R h • (F h - F 1)) (by
    intro h hne
    apply mem_ballFinset.mpr
    by_contra hh
    apply hne
    simp [cutoff_eq_zero hh])

@[simp] theorem localized_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (R : ℕ) (F : Point m → H) (h : Point m) :
    localized R F h = cutoff R h • (F h - F 1) := rfl

theorem localized_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m R : ℕ} (F : Point m → H) {h : Point m} (hh : h ∉ wordBall m (20 * R)) :
    localized R F h = 0 := by simp [cutoff_eq_zero hh]

theorem central_pair_in_inner_ball {m R k : ℕ} (j : Fin m) (hR : 1 ≤ R)
    {h : Point m} (hh : h ∈ wordBall m R) (hk : k ≤ R ^ 2) :
    h * Z m (k : ℤ) ∈ wordBall m (11 * R) := by
  have hz : Z m (k : ℤ) ∈ wordBall m (8 * R + 2) :=
    central_nat_mem_wordBall j k R hk
  exact wordBall_mono (by omega) (mul_mem_wordBall hh hz)

theorem localized_center_difference {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m R k : ℕ} (j : Fin m) (hR : 1 ≤ R) (F : Point m → H)
    {h : Point m} (hh : h ∈ wordBall m R) (hk : k ≤ R ^ 2) :
    localized R F (h * Z m (k : ℤ)) - localized R F h = F (h * Z m (k : ℤ)) - F h := by
  rw [localized_apply, localized_apply,
    cutoff_eq_one hR (central_pair_in_inner_ball j hR hh hk),
    cutoff_eq_one hR (wordBall_mono (by omega : R ≤ 11 * R) hh)]
  simp only [one_smul]
  abel

theorem norm_map_word_le {H : Type*} [NormedAddCommGroup H] {m n : ℕ}
    (F : Point m → H) {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ (h : Point m) (s : Letter m), h ∈ wordBall m n →
      h * s.value ∈ wordBall m n → ‖F (h * s.value) - F h‖ ≤ L)
    (w : List (Letter m)) (hw : w.length ≤ n) :
    ‖F (evaluate w) - F 1‖ ≤ (w.length : ℝ) * L := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    have hwlen : w.length + 1 ≤ n := by simpa only [List.length_append, List.length_singleton] using hw
    have hw' : w.length ≤ n := by omega
    have hprefix : evaluate w ∈ wordBall m n := ⟨w, hw', rfl⟩
    have hlast : evaluate w * s.value ∈ wordBall m n := by
      refine ⟨w ++ [s], hw, ?_⟩
      simp
    have he := hedge (evaluate w) s hprefix hlast
    have ht : ‖F (evaluate w * s.value) - F 1‖ ≤
        ‖F (evaluate w * s.value) - F (evaluate w)‖ + ‖F (evaluate w) - F 1‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (F (evaluate w * s.value)) (F (evaluate w)) (F 1)
    simp only [evaluate_append, evaluate_cons, evaluate_nil, mul_one,
      List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    nlinarith [ih hw']

theorem norm_map_ball_le {H : Type*} [NormedAddCommGroup H] {m n r : ℕ}
    (F : Point m → H) {L : ℝ} (hL : 0 ≤ L) (hr : r ≤ n)
    (hedge : ∀ (h : Point m) (s : Letter m), h ∈ wordBall m n →
      h * s.value ∈ wordBall m n → ‖F (h * s.value) - F h‖ ≤ L)
    {h : Point m} (hh : h ∈ wordBall m r) : ‖F h - F 1‖ ≤ (r : ℝ) * L := by
  obtain ⟨w, hw, rfl⟩ := hh
  exact (norm_map_word_le F hL hedge w (hw.trans hr)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hL)

#print axioms cutoff_step_abs_le
#print axioms localized_center_difference
#print axioms norm_map_ball_le

end
end RicciVerification.HilbertVertical
