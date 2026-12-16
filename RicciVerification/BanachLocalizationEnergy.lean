module

public import RicciVerification.BanachSphereModulus
public import RicciVerification.HilbertLocalizationEnergy

/-! Genuine finite localization of the proved all-k Banach inequality.
The cutoff and coordinate-counting proofs are reused from the checked
Hilbert localization, but every energy here has the original real q power.
No Hilbert structure is assumed on the target. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace RicciVerification.BanachVertical
noncomputable section
open Lattice HilbertVertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def powerEnergy {ι : Type*} (q : ℝ) (f : ι →₀ E) : ℝ :=
  ∑ h ∈ f.support, ‖f h‖^q

def translationPowerEnergy {m : ℕ} (q : ℝ) (g : Point m) (f : Point m →₀ E) : ℝ :=
  powerEnergy q (latticeShift g f - f)

lemma powerEnergy_eq_tsum {ι : Type*} {q : ℝ} (hq : 0 < q) (f : ι →₀ E) :
    powerEnergy q f = ∑' h, ‖f h‖^q := by
  classical
  symm
  apply tsum_eq_sum
  intro h hh
  simp [Finsupp.notMem_support_iff.mp hh, Real.zero_rpow hq.ne']

lemma translationPowerEnergy_eq_tsum {m : ℕ} {q : ℝ} (hq : 0 < q)
    (g : Point m) (f : Point m →₀ E) :
    translationPowerEnergy q g f = ∑' h, ‖f (h * g) - f h‖^q := by
  rw [translationPowerEnergy, powerEnergy_eq_tsum hq]
  rfl

lemma translationPowerEnergy_nonneg {m : ℕ} (q : ℝ) (g : Point m) (f : Point m →₀ E) :
    0 ≤ translationPowerEnergy q g f :=
  Finset.sum_nonneg fun h _ => Real.rpow_nonneg (norm_nonneg _) q

lemma sum_norm_power_le_energy {ι : Type*} {q : ℝ} (hq : 0 < q)
    (s : Finset ι) (f : ι →₀ E) : (∑ h ∈ s, ‖f h‖^q) ≤ powerEnergy q f := by
  classical
  have hs : Summable (fun h => ‖f h‖^q) :=
    summable_of_ne_finset_zero (s := f.support) (fun h hh => by
      simp [Finsupp.notMem_support_iff.mp hh, Real.zero_rpow hq.ne'])
  rw [powerEnergy_eq_tsum hq]
  exact hs.sum_le_tsum s (fun h _ => Real.rpow_nonneg (norm_nonneg _) q)

/-- The actual localized horizontal q-energy, with the original target norm. -/
theorem localized_horizontal_power_le {q : ℝ} (hq : 0 < q) {m n R : ℕ}
    (hR : 1 ≤ R) (hn : 21 * R + 1 ≤ n) (F : Point m → E)
    {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ (h : Point m) (s : Letter m), h ∈ wordBall m n →
      h * s.value ∈ wordBall m n → ‖F (h * s.value) - F h‖ ≤ L)
    (s : Letter m) :
    translationPowerEnergy q s.value (localized R F) ≤
      (wordBallCard m (21 * R) : ℝ) * (4 * L)^q := by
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
  have he : powerEnergy q d = ∑ h ∈ ballFinset m (21 * R), ‖d h‖^q := by
    apply Finset.sum_subset hsub
    intro h _ hh
    simp [Finsupp.notMem_support_iff.mp hh, Real.zero_rpow hq.ne']
  change powerEnergy q d ≤ _
  rw [he]
  calc
    _ ≤ ∑ _h ∈ ballFinset m (21 * R), (4 * L)^q := by
      apply Finset.sum_le_sum
      intro h _
      have hb : ‖d h‖ ≤ 4 * L := by
        simpa only [d, Finsupp.sub_apply, latticeShift_apply] using
          localized_step_norm_le hR hn F hL hedge h s
      exact Real.rpow_le_rpow (norm_nonneg _) hb hq.le
    _ = _ := by simp

/-- Every central pair used for the obstruction survives the actual cutoff. -/
theorem localized_central_power_lower {q : ℝ} (hq : 0 < q) {m R k : ℕ}
    (j : Fin m) (hR : 1 ≤ R) (hk : k ≤ R^2) (F : Point m → E)
    {a : ℝ} (ha : 0 ≤ a)
    (hsep : ∀ h ∈ wordBall m R,
      a * Real.sqrt (k : ℝ) ≤ ‖F (h * Z m (k : ℤ)) - F h‖) :
    (wordBallCard m R : ℝ) * a^q * (Real.sqrt (k : ℝ))^q ≤
      translationPowerEnergy q (Z m (k : ℤ)) (localized R F) := by
  classical
  let d := latticeShift (Z m (k : ℤ)) (localized R F) - localized R F
  have hp (h : Point m) (hh : h ∈ ballFinset m R) :
      a^q * (Real.sqrt (k : ℝ))^q ≤ ‖d h‖^q := by
    have hh' := mem_ballFinset.mp hh
    have hkeep : d h = F (h * Z m (k : ℤ)) - F h := by
      simpa only [d, Finsupp.sub_apply, latticeShift_apply] using
        localized_center_difference j hR F hh' hk
    rw [hkeep, ← Real.mul_rpow ha (Real.sqrt_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (hsep h hh') hq.le
  calc
    _ = ∑ _h ∈ ballFinset m R, a^q * (Real.sqrt (k : ℝ))^q := by simp; ring
    _ ≤ ∑ h ∈ ballFinset m R, ‖d h‖^q := Finset.sum_le_sum hp
    _ ≤ _ := sum_norm_power_le_energy hq _ d

lemma sum_range_shift_eq_Ioc (u : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, u (k + 1)) = ∑ k ∈ Finset.Ioc 0 K, u k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le K)]

/-- Finite horizon of the genuine source q-power inequality. -/
theorem finite_vertical_power [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    (f : Point 1 →₀ E) (K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 K,
      translationPowerEnergy q (Z 1 (k : ℤ)) f / (k : ℝ)^(1 + q / 2)) ≤
    verticalPowerConstant q κ *
      (translationPowerEnergy q (Letter.xPos (0 : Fin 1)).value f +
        translationPowerEnergy q (Letter.yPos (0 : Fin 1)).value f) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hs, he⟩ := source_banach_vertical_inequality hq hκ h f
  simp_rw [← translationPowerEnergy_eq_tsum hq0] at hs he
  have hz (t : ℤ) : central 1 t = Z 1 t := rfl
  simp_rw [hz] at hs he
  rw [← sum_range_shift_eq_Ioc]
  exact (hs.sum_le_tsum (Finset.range K) (fun k _ =>
    div_nonneg (translationPowerEnergy_nonneg _ _ _)
      (Real.rpow_nonneg (by positivity) _))).trans he

def banachLocalizationConstant (q κ : ℝ) : ℝ :=
  2 * (4 : ℝ)^q * verticalPowerConstant q κ * (ballRatioConstant : ℝ)

lemma banachLocalizationConstant_pos {q κ : ℝ} (hκ : 0 < κ) :
    0 < banachLocalizationConstant q κ := by
  have hV := verticalPowerConstant_pos (q := q) hκ
  have hB : 0 < (ballRatioConstant : ℝ) := by norm_num [ballRatioConstant]
  unfold banachLocalizationConstant
  positivity

/-- The full harmonic obstruction from actual cutoff q-energies on Γ₁.
All map hypotheses concern the actual source words. The constant depends
only on the source modulus q,κ and is uniform in R,n and target dimension. -/
theorem finite_banach_localization [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    {n R : ℕ} (hR : 1 ≤ R) (hn : 21 * R + 1 ≤ n) (F : Point 1 → E)
    {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hedge : ∀ (g : Point 1) (s : Letter 1), g ∈ wordBall 1 n →
      g * s.value ∈ wordBall 1 n → ‖F (g * s.value) - F g‖ ≤ L)
    (hsep : ∀ k ∈ Finset.Ioc 0 (R^2), ∀ g ∈ wordBall 1 R,
      a * Real.sqrt (k : ℝ) ≤ ‖F (g * Z 1 (k : ℤ)) - F g‖) :
    a^q * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ)) ≤
      banachLocalizationConstant q κ * L^q := by
  classical
  have hq0 : 0 < q := by linarith
  let U := localized R F
  have hpoint (k : ℕ) (hk : k ∈ Finset.Ioc 0 (R^2)) :
      (wordBallCard 1 R : ℝ) * a^q / (k : ℝ) ≤
        translationPowerEnergy q (Z 1 (k : ℤ)) U / (k : ℝ)^(1 + q / 2) := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
    have he := localized_central_power_lower hq0 (0 : Fin 1) hR
      (Finset.mem_Ioc.mp hk).2 F ha (hsep k hk)
    have hp : 0 < (Real.sqrt (k : ℝ))^q := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hkR) q
    have hd := div_le_div_of_nonneg_right he
      (Real.rpow_nonneg hkR.le (1 + q / 2))
    rw [fractional_denominator_eq hkR] at hd
    have heq : ((wordBallCard 1 R : ℝ) * a^q * (Real.sqrt (k : ℝ))^q) /
        ((k : ℝ) * (Real.sqrt (k : ℝ))^q) =
        (wordBallCard 1 R : ℝ) * a^q / (k : ℝ) := by
      field_simp [hkR.ne', hp.ne']
    rw [fractional_denominator_eq hkR]
    simpa only [heq, U] using hd
  have hlo : (wordBallCard 1 R : ℝ) *
      (a^q * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ))) ≤
      ∑ k ∈ Finset.Ioc 0 (R^2),
        translationPowerEnergy q (Z 1 (k : ℤ)) U / (k : ℝ)^(1 + q / 2) := by
    calc
      _ = ∑ k ∈ Finset.Ioc 0 (R^2), (wordBallCard 1 R : ℝ) * a^q / (k : ℝ) := by
        rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := Finset.sum_le_sum hpoint
  have hglobal := finite_vertical_power hq hκ h U (R^2)
  have hx := localized_horizontal_power_le hq0 hR hn F hL hedge (Letter.xPos (0 : Fin 1))
  have hy := localized_horizontal_power_le hq0 hR hn F hL hedge (Letter.yPos (0 : Fin 1))
  have hcard : (0 : ℝ) < wordBallCard 1 R := by exact_mod_cast wordBallCard_pos 1 R
  have hratio : (wordBallCard 1 (21 * R) : ℝ) ≤
      (ballRatioConstant : ℝ) * wordBallCard 1 R := by
    exact_mod_cast wordBallCard_twentyOne (Or.inl rfl) hR
  have hV := verticalPowerConstant_pos (q := q) hκ
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hL] at hx hy
  apply le_of_mul_le_mul_left (a := (wordBallCard 1 R : ℝ)) ?_ hcard
  have hh := mul_le_mul_of_nonneg_left (add_le_add hx hy) hV.le
  have hb : (wordBallCard 1 R : ℝ) *
      (a^q * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ))) ≤
      2 * (4 : ℝ)^q * verticalPowerConstant q κ *
        (wordBallCard 1 (21 * R) : ℝ) * L^q := by
    nlinarith [hlo.trans hglobal]
  exact hb.trans (by
    have ht := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ 2 * (4 : ℝ)^q * verticalPowerConstant q κ * L^q by positivity)
    unfold banachLocalizationConstant
    nlinarith)

#print axioms localized_horizontal_power_le
#print axioms localized_central_power_lower
#print axioms finite_vertical_power
#print axioms finite_banach_localization

end
end RicciVerification.BanachVertical
