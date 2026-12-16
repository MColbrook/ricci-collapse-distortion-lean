module

public import RicciVerification.BanachVerticalDyadicLp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact dyadic counting for the paper's fractional central weight
k^(-1-q/2). Every positive integer is included. This converts the actual
lp binary-control sequence to a genuine summable weighted energy. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2^j : ℕ) : ℝ) = (Real.sqrt 2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), ih, pow_succ]

lemma dyadicDecay_pow_eq_inv_sqrt_two_pow (j : ℕ) :
    dyadicDecay^j = (Real.sqrt ((2^j : ℕ) : ℝ))⁻¹ := by
  unfold dyadicDecay
  rw [inv_pow, sqrt_two_pow]

lemma fractional_denominator_eq {x q : ℝ} (hx : 0 < x) :
    x^(1 + q / 2) = x * (Real.sqrt x)^q := by
  rw [Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  congr 1
  ring

def fractionalTerm (q : ℝ) (D : ℕ → ℝ) (k : ℕ) : ℝ :=
  (D k)^q / (k : ℝ)^(1 + q / 2)

lemma fractionalTerm_nonneg {q : ℝ} {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (k : ℕ) :
    0 ≤ fractionalTerm q D k := by
  unfold fractionalTerm
  exact div_nonneg (Real.rpow_nonneg (hD k) q) (Real.rpow_nonneg (by positivity) _)

/-- Each complete actual dyadic shell contributes at most one q-power
of the actual binary-control sequence. -/
theorem fractional_shell_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hq : 0 < q)
    {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (b : lp (fun _ : ℕ => ℝ) p)
    (hb : ∀ j, 0 ≤ b j)
    (hcontrol : ∀ j k : ℕ, k < 2^(j + 1) → dyadicDecay^j * D k ≤ b j) (j : ℕ) :
    (∑ k ∈ Ico (2^j) (2^(j + 1)), fractionalTerm q D k) ≤ (b j)^q := by
  have htN : 0 < (2 : ℕ)^j := by positivity
  have htR : (0 : ℝ) < ((2^j : ℕ) : ℝ) := by exact_mod_cast htN
  have hsingle (k : ℕ) (hk : k ∈ Ico (2^j) (2^(j + 1))) :
      fractionalTerm q D k ≤ (b j)^q / ((2^j : ℕ) : ℝ) := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp hk
    have hkN : 0 < k := lt_of_lt_of_le htN hl
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkN
    have htk : (((2^j : ℕ) : ℝ)) ≤ k := by exact_mod_cast hl
    have htroot : 0 < Real.sqrt ((2^j : ℕ) : ℝ) := Real.sqrt_pos.mpr htR
    have hkroot : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
    have hctl : D k / Real.sqrt ((2^j : ℕ) : ℝ) ≤ b j := by
      simpa only [dyadicDecay_pow_eq_inv_sqrt_two_pow, div_eq_mul_inv, mul_comm] using hcontrol j k hu
    have hDb : D k ≤ Real.sqrt (k : ℝ) * b j := by
      calc
        D k ≤ b j * Real.sqrt ((2^j : ℕ) : ℝ) := (div_le_iff₀ htroot).mp hctl
        _ ≤ b j * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htk) (hb j)
        _ = _ := mul_comm _ _
    have hp := Real.rpow_le_rpow (hD k) hDb hq.le
    rw [Real.mul_rpow hkroot.le (hb j)] at hp
    have hrootpow : 0 < (Real.sqrt (k : ℝ))^q := Real.rpow_pos_of_pos hkroot q
    unfold fractionalTerm
    rw [fractional_denominator_eq hkR]
    calc
      _ ≤ ((Real.sqrt (k : ℝ))^q * (b j)^q) /
          ((k : ℝ) * (Real.sqrt (k : ℝ))^q) :=
        div_le_div_of_nonneg_right hp (mul_pos hkR hrootpow).le
      _ = (b j)^q / (k : ℝ) := by field_simp [hkR.ne', hrootpow.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg (hb j) q) htR htk
  calc
    _ ≤ ∑ _k ∈ Ico (2^j) (2^(j + 1)), (b j)^q / ((2^j : ℕ) : ℝ) := sum_le_sum hsingle
    _ = (b j)^q := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hc : (2 : ℕ)^(j + 1) - 2^j = 2^j := by rw [pow_succ]; omega
      rw [hc]
      field_simp

/-- The actual weighted central-energy series over all positive integers
is summable and bounded by the binary-control lp q-moment. -/
theorem fractionalEnergy_le_binaryControl {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hq : 0 < q) (hp : p.toReal = q) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (b : lp (fun _ : ℕ => ℝ) p) (hb : ∀ j, 0 ≤ b j)
    (hcontrol : ∀ j k : ℕ, k < 2^(j + 1) → dyadicDecay^j * D k ≤ b j) :
    Summable (fun k : ℕ => fractionalTerm q D (k + 1)) ∧
      (∑' k : ℕ, fractionalTerm q D (k + 1)) ≤ ‖b‖^q := by
  have hdyadic (J : ℕ) : (∑ k ∈ Ico 1 (2^J), fractionalTerm q D k) ≤
      ∑ j ∈ range J, (b j)^q := by
    induction J with
    | zero => simp
    | succ J ih =>
      have h1 : 1 ≤ (2 : ℕ)^J := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^J)
      have h2 : (2 : ℕ)^J ≤ 2^(J + 1) := by rw [pow_succ]; omega
      rw [sum_range_succ, ← sum_Ico_consecutive _ h1 h2]
      exact add_le_add ih (fractional_shell_le hq hD b hb hcontrol J)
  have hshift (K : ℕ) : (∑ n ∈ range K, fractionalTerm q D (n + 1)) =
      ∑ k ∈ Ico 1 (K + 1), fractionalTerm q D k := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, sum_Ico_succ_top (show 1 ≤ K + 1 by omega)]
  have hpartial (K : ℕ) : (∑ n ∈ range K, fractionalTerm q D (n + 1)) ≤ ‖b‖^q := by
    rw [hshift]
    have hK : K + 1 ≤ (2 : ℕ)^(K + 1) := (show K + 1 < (2 : ℕ)^(K + 1) from Nat.lt_two_pow_self).le
    have hsub : Ico 1 (K + 1) ⊆ Ico 1 (2^(K + 1)) := by
      intro k hk
      obtain ⟨hl, hu⟩ := mem_Ico.mp hk
      exact mem_Ico.mpr ⟨hl, lt_of_lt_of_le hu hK⟩
    calc
      _ ≤ ∑ k ∈ Ico 1 (2^(K + 1)), fractionalTerm q D k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => fractionalTerm_nonneg hD k)
      _ ≤ ∑ j ∈ range (K + 1), (b j)^q := hdyadic (K + 1)
      _ = ∑ j ∈ range (K + 1), ‖b j‖^p.toReal := by
        apply sum_congr rfl
        intro j hj
        rw [Real.norm_of_nonneg (hb j), hp]
      _ ≤ ‖b‖^p.toReal := lp.sum_rpow_le_norm_rpow (by simpa only [hp] using hq) b _
      _ = ‖b‖^q := by rw [hp]
  have hs : Summable (fun k : ℕ => fractionalTerm q D (k + 1)) :=
    summable_of_sum_range_le (fun k => fractionalTerm_nonneg hD (k + 1)) hpartial
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpartial⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Full actual fractional difference energy from the actual dyadic bands,
with the geometric Hardy constant and the paper's exact denominator. -/
theorem fractionalEnergy_le_dyadicBands {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hq : 0 < q) (hp : p.toReal = q) (C : V ≃ₗᵢ[ℝ] V) (v : V)
    (a : lp (fun _ : ℕ => ℝ) p) (ha : ∀ j, a j = dyadicBandMagnitude C v j) :
    Summable (fun k : ℕ => ‖isometryDifference C (k + 1) v‖^q / ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ∧
      (∑' k : ℕ, ‖isometryDifference C (k + 1) v‖^q / ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ≤
        (2 * dyadicHardyConstant^3)^q * ‖a‖^q := by
  obtain ⟨b, hb, hcontrol, hbn⟩ := exists_binaryControl_lp C v a ha
  obtain ⟨hs, hsum⟩ := fractionalEnergy_le_binaryControl hq hp (fun k => norm_nonneg _) b hb hcontrol
  refine ⟨hs, hsum.trans ?_⟩
  have hK : 0 ≤ 2 * dyadicHardyConstant^3 := by have := dyadicHardyConstant_pos; positivity
  have hpw := Real.rpow_le_rpow (norm_nonneg b) hbn hq.le
  rw [Real.mul_rpow hK (norm_nonneg a)] at hpw
  exact hpw

#print axioms fractional_shell_le
#print axioms fractionalEnergy_le_binaryControl
#print axioms fractionalEnergy_le_dyadicBands

end
end RicciVerification.BanachVertical
