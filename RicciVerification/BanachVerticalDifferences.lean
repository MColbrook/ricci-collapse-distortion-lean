module

public import RicciVerification.BanachVerticalIsometryAlgebra
public import RicciVerification.BanachVerticalHardy
import Mathlib.Tactic.Module

/-! Actual first and second central differences, finite binary expansion,
and Marchaud recursion. These are exact isometry identities and proved
norm comparisons, used to convert actual dyadic bands to fractional energy. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
namespace RicciVerification.BanachVertical
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def isometryDifference (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) : V := (C^t) v - v

def secondIsometryDifference (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) : V :=
  isometryDifference C t (isometryDifference C t v)

lemma norm_isometryDifference_le (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) :
    ‖isometryDifference C t v‖ ≤ 2 * ‖v‖ := by
  have h := norm_sub_le ((C^t) v) v
  rw [(C^t).norm_map] at h
  exact h.trans_eq (by ring)

lemma norm_secondIsometryDifference_le (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) :
    ‖secondIsometryDifference C t v‖ ≤ 4 * ‖v‖ := by
  exact (norm_isometryDifference_le C t (isometryDifference C t v)).trans
    (by nlinarith [norm_isometryDifference_le C t v])

lemma isometryDifference_sub (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (u v : V) :
    isometryDifference C t (u - v) = isometryDifference C t u - isometryDifference C t v := by
  unfold isometryDifference
  rw [map_sub]
  module

lemma secondIsometryDifference_sub (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (u v : V) :
    secondIsometryDifference C t (u - v) =
      secondIsometryDifference C t u - secondIsometryDifference C t v := by
  simp only [secondIsometryDifference, isometryDifference_sub]

lemma norm_isometryDifference_add_le (C : V ≃ₗᵢ[ℝ] V) (v : V) (n m : ℕ) :
    ‖isometryDifference C (n + m) v‖ ≤
      ‖isometryDifference C n v‖ + ‖isometryDifference C m v‖ := by
  have he : isometryDifference C (n + m) v =
      (C^n) (isometryDifference C m v) + isometryDifference C n v := by
    unfold isometryDifference
    rw [pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
    module
  rw [he]
  have hn := norm_add_le ((C^n) (isometryDifference C m v)) (isometryDifference C n v)
  rw [(C^n).norm_map] at hn
  linarith

/-- Genuine finite binary expansion bound, proved by splitting at powers
of two; no digit or spectral conclusion is assumed. -/
theorem binary_displacement_bound (C : V ≃ₗᵢ[ℝ] V) (v : V) (j k : ℕ)
    (hk : k < 2^(j + 1)) :
    ‖isometryDifference C k v‖ ≤ ∑ l ∈ range (j + 1), ‖isometryDifference C (2^l) v‖ := by
  induction j generalizing k with
  | zero =>
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl <;> simp [isometryDifference]
  | succ j ih =>
    have hpow : (2 : ℕ)^(j + 1 + 1) = 2 * 2^(j + 1) := by rw [pow_succ]; omega
    by_cases hsmall : k < 2^(j + 1)
    · have h := ih k hsmall
      rw [sum_range_succ]
      linarith [norm_nonneg (isometryDifference C (2^(j + 1)) v)]
    · have hle : 2^(j + 1) ≤ k := by omega
      have hrem : k - 2^(j + 1) < 2^(j + 1) := by rw [hpow] at hk; omega
      have hi := ih (k - 2^(j + 1)) hrem
      have hs := norm_isometryDifference_add_le C v (2^(j + 1)) (k - 2^(j + 1))
      rw [Nat.add_sub_of_le hle] at hs
      rw [sum_range_succ]
      linarith

/-- The actual first difference is the mean of its doubled difference
minus its second difference. -/
theorem marchaud_difference_bound (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) :
    ‖isometryDifference C t v‖ ≤
      (‖isometryDifference C (2 * t) v‖ + ‖secondIsometryDifference C t v‖) / 2 := by
  have hp : C^(2 * t) = C^t * C^t := by rw [show 2 * t = t + t by omega, pow_add]
  have he : isometryDifference C t v = (1 / 2 : ℝ) • isometryDifference C (2 * t) v -
      (1 / 2 : ℝ) • secondIsometryDifference C t v := by
    unfold secondIsometryDifference isometryDifference
    rw [hp, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
    module
  rw [he]
  have hn := norm_sub_le ((1 / 2 : ℝ) • isometryDifference C (2 * t) v)
    ((1 / 2 : ℝ) • secondIsometryDifference C t v)
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hn
  linarith

lemma sum_dyadic_isometryBand (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) :
    (∑ l ∈ range j, isometryBand C (2^l) v) = v - symmetricAverage C (2^j) v := by
  induction j with
  | zero => simp [symmetricAverage]
  | succ j ih =>
    have hpow : (2 : ℕ)^(j + 1) = 2 * 2^j := by rw [pow_succ]; omega
    rw [sum_range_succ, ih, isometryBand, hpow]
    module

/-- Exact second-difference identity for the actual symmetric average. -/
lemma second_difference_symmetricAverage (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    secondIsometryDifference C t (symmetricAverage C t v) =
      (-4 : ℝ) • (C^t) (isometryBand C t v) := by
  have hinv (w : V) : (C^t) (((C⁻¹)^t) w) = w := by
    rw [inv_pow]
    exact (C^t).apply_symm_apply w
  unfold secondIsometryDifference isometryDifference isometryBand
  rw [symmetricAverage_double C ht]
  simp only [map_sub, map_smul, map_add, hinv]
  module

lemma norm_second_symmetricAverage (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    ‖secondIsometryDifference C t (symmetricAverage C t v)‖ = 4 * ‖isometryBand C t v‖ := by
  rw [second_difference_symmetricAverage C ht, norm_smul, (C^t).norm_map]
  norm_num

/-- Actual dyadic second differences are controlled by the preceding
actual symmetric-average bands, including the current band. -/
theorem dyadic_second_difference_bound (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) :
    ‖secondIsometryDifference C (2^j) v‖ ≤
      4 * (∑ l ∈ range (j + 1), ‖isometryBand C (2^l) v‖) := by
  let t := (2 : ℕ)^j
  have ht : 0 < t := by dsimp [t]; positivity
  have he : secondIsometryDifference C t v =
      secondIsometryDifference C t (v - symmetricAverage C t v) +
        secondIsometryDifference C t (symmetricAverage C t v) := by
    rw [secondIsometryDifference_sub]
    module
  have hnorm := norm_add_le (secondIsometryDifference C t (v - symmetricAverage C t v))
    (secondIsometryDifference C t (symmetricAverage C t v))
  rw [← he, norm_second_symmetricAverage C ht] at hnorm
  have hrest := norm_secondIsometryDifference_le C t (v - symmetricAverage C t v)
  have hsum : ‖v - symmetricAverage C t v‖ ≤ ∑ l ∈ range j, ‖isometryBand C (2^l) v‖ := by
    rw [← sum_dyadic_isometryBand C v j]
    exact norm_sum_le _ _
  change ‖secondIsometryDifference C t v‖ ≤ _
  rw [sum_range_succ]
  nlinarith

def dyadicBandMagnitude (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) : ℝ :=
  dyadicDecay^j * ‖isometryBand C (2^j) v‖

def dyadicSecondMagnitude (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) : ℝ :=
  dyadicDecay^j * ‖secondIsometryDifference C (2^j) v‖

def dyadicFirstMagnitude (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) : ℝ :=
  dyadicDecay^j * ‖isometryDifference C (2^j) v‖

lemma weighted_prefix_identity (r : ℝ) (a : ℕ → ℝ) (j : ℕ) :
    r^j * (∑ l ∈ range (j + 1), a l) =
      r^j * a j + ∑ l ∈ range j, r^(j - l) * (r^l * a l) := by
  rw [sum_range_succ, mul_add, mul_sum]
  have hs : (∑ l ∈ range j, r^j * a l) =
      ∑ l ∈ range j, r^(j - l) * (r^l * a l) := by
    apply sum_congr rfl
    intro l hl
    have he : j - l + l = j := Nat.sub_add_cancel (Nat.le_of_lt (mem_range.mp hl))
    rw [← mul_assoc, ← pow_add, he]
  rw [hs]
  ring

theorem dyadic_second_prefix_bound (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) :
    dyadicSecondMagnitude C v j ≤ 4 * (dyadicBandMagnitude C v j +
      ∑ l ∈ range j, dyadicDecay^(j - l) * dyadicBandMagnitude C v l) := by
  have hs := mul_le_mul_of_nonneg_left (dyadic_second_difference_bound C v j)
    (pow_nonneg dyadicDecay_pos.le j)
  change dyadicDecay^j * ‖secondIsometryDifference C (2^j) v‖ ≤ _
  calc
    _ ≤ dyadicDecay^j * (4 * ∑ l ∈ range (j + 1), ‖isometryBand C (2^l) v‖) := hs
    _ = _ := by
      rw [show dyadicDecay^j * (4 * ∑ l ∈ range (j + 1), ‖isometryBand C (2^l) v‖) =
        4 * (dyadicDecay^j * ∑ l ∈ range (j + 1), ‖isometryBand C (2^l) v‖) by ring,
        weighted_prefix_identity]
      rfl

theorem dyadic_first_recurrence (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) :
    dyadicFirstMagnitude C v j ≤ dyadicDecay * dyadicFirstMagnitude C v (j + 1) +
      (1 / 2 : ℝ) * dyadicSecondMagnitude C v j := by
  have hs := mul_le_mul_of_nonneg_left (marchaud_difference_bound C (2^j) v)
    (pow_nonneg dyadicDecay_pos.le j)
  have hpow : (2 : ℕ)^(j + 1) = 2 * 2^j := by rw [pow_succ]; omega
  rw [← hpow] at hs
  have hr : dyadicDecay * dyadicDecay^(j + 1) = dyadicDecay^j / 2 := by
    rw [pow_succ]
    calc
      _ = dyadicDecay^j * dyadicDecay^2 := by ring
      _ = _ := by rw [dyadicDecay_sq]; ring
  have hcoef (D : ℝ) : dyadicDecay * (dyadicDecay^(j + 1) * D) = (dyadicDecay^j / 2) * D := by
    rw [← mul_assoc, hr]
  unfold dyadicFirstMagnitude dyadicSecondMagnitude
  calc
    _ ≤ dyadicDecay^j * ((‖isometryDifference C (2^(j + 1)) v‖ +
      ‖secondIsometryDifference C (2^j) v‖) / 2) := hs
    _ = _ := by rw [hcoef]; ring

lemma dyadicFirstMagnitude_le (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) :
    dyadicFirstMagnitude C v j ≤ 2 * ‖v‖ := by
  have hp : dyadicDecay^j ≤ 1 := pow_le_one₀ dyadicDecay_pos.le dyadicDecay_lt_one.le
  have hm := mul_le_mul_of_nonneg_left (norm_isometryDifference_le C (2^j) v)
    (pow_nonneg dyadicDecay_pos.le j)
  unfold dyadicFirstMagnitude
  exact hm.trans (by nlinarith [norm_nonneg v])

#print axioms binary_displacement_bound
#print axioms marchaud_difference_bound
#print axioms dyadic_second_difference_bound
#print axioms dyadic_second_prefix_bound
#print axioms dyadic_first_recurrence

end
end RicciVerification.BanachVertical
