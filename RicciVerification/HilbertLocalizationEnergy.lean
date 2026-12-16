module

public import RicciVerification.HilbertLocalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual finite-energy localization and central-pair retention. The
analytic global inequality is applied to the constructed finitely supported
cutoff map; finite-ball growth is the checked coordinate-counting theorem.
Map-distance hypotheses below are explicit inputs to be discharged by the
actual metric embedding in HilbertDistortion. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace RicciVerification.HilbertVertical

noncomputable section

open Lattice

theorem localized_step_decomposition {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (R : ℕ) (F : Point m → H) (h s : Point m) :
    localized R F (h * s) - localized R F h =
      cutoff R (h * s) • (F (h * s) - F h) +
        (cutoff R (h * s) - cutoff R h) • (F h - F 1) := by
  simp only [localized_apply, smul_sub, sub_smul]
  abel

theorem localized_step_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m R : ℕ} (hR : 1 ≤ R) (F : Point m → H) (s : Point m)
    (hs : s ∈ wordBall m 1) {h : Point m} (hh : h ∉ wordBall m (21 * R)) :
    localized R F (h * s) - localized R F h = 0 := by
  have hh0 : h ∉ wordBall m (20 * R) := fun hb => hh (wordBall_mono (by omega) hb)
  have hhs0 : h * s ∉ wordBall m (20 * R) := by
    intro hb
    have ht : h ∈ wordBall m (20 * R + 1) := by
      simpa only [mul_inv_cancel_right] using mul_mem_wordBall hb (inv_mem_wordBall hs)
    exact hh (wordBall_mono (by omega) ht)
  rw [localized_eq_zero F hhs0, localized_eq_zero F hh0, sub_self]

theorem localized_step_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m n R : ℕ} (hR : 1 ≤ R) (hn : 21 * R + 1 ≤ n) (F : Point m → H)
    {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ (h : Point m) (s : Letter m), h ∈ wordBall m n →
      h * s.value ∈ wordBall m n → ‖F (h * s.value) - F h‖ ≤ L)
    (h : Point m) (s : Letter m) :
    ‖localized R F (h * s.value) - localized R F h‖ ≤ 4 * L := by
  by_cases hh : h ∈ wordBall m (21 * R)
  · have hh' := wordBall_mono (show 21 * R ≤ n by omega) hh
    have hhs := wordBall_mono hn (mul_mem_wordBall hh (letter_mem_wordBall s))
    have he := hedge h s hh' hhs
    have ha : ‖F h - F 1‖ ≤ 21 * (R : ℝ) * L := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        norm_map_ball_le F hL (show 21 * R ≤ n by omega) hedge hh
    have hc : |cutoff R (h * s.value)| ≤ 1 := by
      rw [abs_of_nonneg (cutoff_nonneg R _)]
      exact cutoff_le_one hR _
    have hd := cutoff_step_abs_le hR s.value (letter_mem_wordBall s) h
    have hRr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hcoef : (1 / (9 * (R : ℝ))) * (21 * (R : ℝ) * L) = (7 / 3 : ℝ) * L := by
      field_simp
      <;> ring
    calc
      _ ≤ |cutoff R (h * s.value)| * ‖F (h * s.value) - F h‖ +
          |cutoff R (h * s.value) - cutoff R h| * ‖F h - F 1‖ := by
        rw [localized_step_decomposition]
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
          (cutoff R (h * s.value) • (F (h * s.value) - F h))
          ((cutoff R (h * s.value) - cutoff R h) • (F h - F 1))
      _ ≤ 1 * L + (1 / (9 * (R : ℝ))) * (21 * (R : ℝ) * L) :=
        add_le_add (mul_le_mul hc he (norm_nonneg _) (by norm_num))
          (mul_le_mul hd ha (norm_nonneg _) (by positivity))
      _ ≤ _ := by rw [hcoef]; nlinarith
  · rw [localized_step_eq_zero hR F s.value (letter_mem_wordBall s) hh, norm_zero]
    positivity

theorem localized_horizontal_energy_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m n R : ℕ} (hR : 1 ≤ R) (hn : 21 * R + 1 ≤ n) (F : Point m → H)
    {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ (h : Point m) (s : Letter m), h ∈ wordBall m n →
      h * s.value ∈ wordBall m n → ‖F (h * s.value) - F h‖ ≤ L)
    (s : Letter m) :
    differenceEnergy s.value (localized R F) ≤ (wordBallCard m (21 * R) : ℝ) * (4 * L)^2 := by
  classical
  let d := latticeShift s.value (localized R F) - localized R F
  have hsub : d.support ⊆ ballFinset m (21 * R) := by
    intro h hh
    apply mem_ballFinset.mpr
    by_contra hb
    have hz : d h = 0 := by
      simpa only [d, Finsupp.sub_apply, latticeShift_apply] using
        localized_step_eq_zero hR F s.value (letter_mem_wordBall s) hb
    exact Finsupp.mem_support_iff.mp hh hz
  have he : energy d = ∑ h ∈ ballFinset m (21 * R), ‖d h‖^2 := by
    apply Finset.sum_subset hsub
    intro h _ hh
    simp [Finsupp.notMem_support_iff.mp hh]
  change energy d ≤ _
  rw [he]
  calc
    _ ≤ ∑ _h ∈ ballFinset m (21 * R), (4 * L)^2 := by
      apply Finset.sum_le_sum
      intro h _
      have hb : ‖d h‖ ≤ 4 * L := by
        simpa only [d, Finsupp.sub_apply, latticeShift_apply] using
          localized_step_norm_le hR hn F hL hedge h s
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by simp

theorem sum_norm_sq_le_energy {ι H : Type*} [NormedAddCommGroup H]
    (s : Finset ι) (f : ι →₀ H) : (∑ h ∈ s, ‖f h‖^2) ≤ energy f := by
  classical
  have hs : Summable (fun h => ‖f h‖^2) :=
    summable_of_ne_finset_zero (s := f.support) (fun h hh => by
      simp [Finsupp.notMem_support_iff.mp hh])
  rw [energy_eq_tsum]
  exact hs.sum_le_tsum s (fun h _ => sq_nonneg _)

theorem localized_central_energy_lower {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m R k : ℕ} (j : Fin m) (hR : 1 ≤ R) (hk : k ≤ R ^ 2) (F : Point m → H)
    {a : ℝ} (ha : 0 ≤ a)
    (hsep : ∀ h ∈ wordBall m R, a * Real.sqrt (k : ℝ) ≤ ‖F (h * Z m (k : ℤ)) - F h‖) :
    (wordBallCard m R : ℝ) * a^2 * (k : ℝ) ≤ differenceEnergy (Z m (k : ℤ)) (localized R F) := by
  classical
  let d := latticeShift (Z m (k : ℤ)) (localized R F) - localized R F
  have hp (h : Point m) (hh : h ∈ ballFinset m R) : a^2 * (k : ℝ) ≤ ‖d h‖^2 := by
    have hh' := mem_ballFinset.mp hh
    have hkeep : d h = F (h * Z m (k : ℤ)) - F h := by
      simpa only [d, Finsupp.sub_apply, latticeShift_apply] using
        localized_center_difference j hR F hh' hk
    rw [hkeep]
    calc
      _ = (a * Real.sqrt (k : ℝ))^2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hsep h hh') 2
  calc
    _ = ∑ _h ∈ ballFinset m R, a^2 * (k : ℝ) := by simp; ring
    _ ≤ ∑ h ∈ ballFinset m R, ‖d h‖^2 := Finset.sum_le_sum hp
    _ ≤ _ := sum_norm_sq_le_energy _ d

/-- The complete finite localization estimate, with all metric-map inputs
explicit. It is later applied to the actual dilated orbit configurations. -/
theorem finite_localization_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m n R : ℕ} (hm : m = 1 ∨ m = 2) (j : Fin m)
    (hR : 1 ≤ R) (hn : 21 * R + 1 ≤ n) (F : Point m → H)
    {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hedge : ∀ (h : Point m) (s : Letter m), h ∈ wordBall m n →
      h * s.value ∈ wordBall m n → ‖F (h * s.value) - F h‖ ≤ L)
    (hsep : ∀ k ∈ Finset.Ioc 0 (R^2), ∀ h ∈ wordBall m R,
      a * Real.sqrt (k : ℝ) ≤ ‖F (h * Z m (k : ℤ)) - F h‖) :
    a^2 * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ)) ≤
      147456 * (ballRatioConstant : ℝ) * L^2 := by
  classical
  let U := localized R F
  have hpoint (k : ℕ) (hk : k ∈ Finset.Ioc 0 (R^2)) :
      (wordBallCard m R : ℝ) * a^2 / (k : ℝ) ≤ verticalTerm U k := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
    have he := localized_central_energy_lower j hR (Finset.mem_Ioc.mp hk).2 F ha (hsep k hk)
    have hd := div_le_div_of_nonneg_right he (sq_nonneg (k : ℝ))
    have heq : ((wordBallCard m R : ℝ) * a^2 * (k : ℝ)) / (k : ℝ)^2 =
        (wordBallCard m R : ℝ) * a^2 / (k : ℝ) := by field_simp <;> ring
    simpa only [verticalTerm, U, heq] using hd
  have hlo : (wordBallCard m R : ℝ) *
        (a^2 * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ))) ≤
      ∑ k ∈ Finset.Ioc 0 (R^2), verticalTerm U k := by
    calc
      _ = ∑ k ∈ Finset.Ioc 0 (R^2), (wordBallCard m R : ℝ) * a^2 / (k : ℝ) := by
        rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := Finset.sum_le_sum hpoint
  have hglobal := finite_vertical_hilbert U j (R^2)
  have hx : differenceEnergy (X j 1) U ≤ (wordBallCard m (21 * R) : ℝ) * (4 * L)^2 :=
    localized_horizontal_energy_le hR hn F hL hedge (Letter.xPos j)
  have hy : differenceEnergy (Y j 1) U ≤ (wordBallCard m (21 * R) : ℝ) * (4 * L)^2 :=
    localized_horizontal_energy_le hR hn F hL hedge (Letter.yPos j)
  have hcard : (0 : ℝ) < wordBallCard m R := by exact_mod_cast wordBallCard_pos m R
  have hratio : (wordBallCard m (21 * R) : ℝ) ≤
      (ballRatioConstant : ℝ) * wordBallCard m R := by
    exact_mod_cast wordBallCard_twentyOne hm hR
  apply le_of_mul_le_mul_left (a := (wordBallCard m R : ℝ)) ?_ hcard
  calc
    _ ≤ 147456 * (wordBallCard m (21 * R) : ℝ) * L^2 := by nlinarith
    _ ≤ (wordBallCard m R : ℝ) * (147456 * (ballRatioConstant : ℝ) * L^2) := by
      have ht := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 147456 * L^2 by positivity)
      nlinarith

#print axioms localized_horizontal_energy_le
#print axioms localized_central_energy_lower
#print axioms finite_localization_inequality

end
end RicciVerification.HilbertVertical
