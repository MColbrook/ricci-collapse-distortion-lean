module

public import RicciVerification.BanachVerticalDifferences

/-! Actual dyadic band-to-difference conversion in lp. The geometric
prefix/tail operators are the attributed checked Tau Ceti operators reused
in `BanachVerticalHardy`; every dominated sequence here is constructed as
an actual lp element. Marchaud's boundary term is proved to vanish. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem exists_dyadic_second_lp (C : V ≃ₗᵢ[ℝ] V) (v : V)
    (a : lp (fun _ : ℕ => ℝ) p) (ha : ∀ j, a j = dyadicBandMagnitude C v j) :
    ∃ s : lp (fun _ : ℕ => ℝ) p, (∀ j, s j = dyadicSecondMagnitude C v j) ∧
      ‖s‖ ≤ 4 * dyadicHardyConstant * ‖a‖ := by
  have hr := dyadicDecay_pos
  obtain ⟨b, hb, hbn⟩ := exists_geometric_prefix a dyadicDecay_pos.le dyadicDecay_lt_one
  have ha0 (j : ℕ) : 0 ≤ a j := by rw [ha]; unfold dyadicBandMagnitude; positivity
  have hb0 (j : ℕ) : 0 ≤ b j := by
    rw [hb]
    exact add_nonneg (ha0 j) (sum_nonneg fun k _ => mul_nonneg (pow_nonneg dyadicDecay_pos.le _) (ha0 k))
  have hdom (j : ℕ) : dyadicSecondMagnitude C v j ≤ 4 * b j := by
    have hs := dyadic_second_prefix_bound C v j
    simpa only [hb, ha] using hs
  obtain ⟨s, hs, hsn⟩ := exists_lp_of_nonneg_dom
    (fun j => by unfold dyadicSecondMagnitude; positivity) b hb0 (by norm_num : (0 : ℝ) ≤ 4) hdom
  refine ⟨s, hs, ?_⟩
  change ‖s‖ ≤ 4 * (1 - dyadicDecay)⁻¹ * ‖a‖
  nlinarith [norm_nonneg a]

/-- Actual dyadic first differences form an lp sequence whenever the
actual dyadic bands do, with a uniform geometric Hardy bound. -/
theorem exists_dyadic_first_lp (C : V ≃ₗᵢ[ℝ] V) (v : V)
    (a : lp (fun _ : ℕ => ℝ) p) (ha : ∀ j, a j = dyadicBandMagnitude C v j) :
    ∃ d : lp (fun _ : ℕ => ℝ) p, (∀ j, d j = dyadicFirstMagnitude C v j) ∧
      ‖d‖ ≤ 2 * dyadicHardyConstant^2 * ‖a‖ := by
  have hr := dyadicDecay_pos
  obtain ⟨s, hs, hsn⟩ := exists_dyadic_second_lp C v a ha
  have hs0 (j : ℕ) : 0 ≤ s j := by rw [hs]; unfold dyadicSecondMagnitude; positivity
  obtain ⟨t, ht, htn⟩ := lp.exists_forall_hasSum_pow_smul_add_and_norm_le s
    dyadicDecay_pos.le dyadicDecay_lt_one
  have ht0 (j : ℕ) : 0 ≤ t j := by
    rw [← (ht j).tsum_eq]
    exact tsum_nonneg fun k => by
      rw [smul_eq_mul]
      exact mul_nonneg (pow_nonneg dyadicDecay_pos.le _) (hs0 _)
  have hdom (j : ℕ) : dyadicFirstMagnitude C v j ≤ (1 / 2 : ℝ) * t j := by
    have hstep (i : ℕ) : dyadicFirstMagnitude C v i ≤
        dyadicDecay * dyadicFirstMagnitude C v (i + 1) + (1 / 2 : ℝ) * s i := by
      rw [hs]
      exact dyadic_first_recurrence C v i
    have hseries : HasSum (fun k : ℕ => dyadicDecay^k * ((1 / 2 : ℝ) * s (j + k)))
        ((1 / 2 : ℝ) * t j) := by
      exact ((ht j).mul_left (1 / 2 : ℝ)).congr_fun (fun k => by
        simp [smul_eq_mul, Nat.add_comm, mul_assoc, mul_left_comm, mul_comm])
    exact bounded_recurrence_le_sum dyadicDecay_pos.le dyadicDecay_lt_one hstep
      (dyadicFirstMagnitude_le C v) j hseries
  obtain ⟨d, hd, hdn⟩ := exists_lp_of_nonneg_dom
    (fun j => by unfold dyadicFirstMagnitude; positivity) t ht0 (by norm_num : (0 : ℝ) ≤ 1 / 2) hdom
  refine ⟨d, hd, ?_⟩
  have hK := dyadicHardyConstant_pos
  change ‖t‖ ≤ dyadicHardyConstant * ‖s‖ at htn
  calc
    ‖d‖ ≤ (1 / 2 : ℝ) * ‖t‖ := hdn
    _ ≤ (1 / 2 : ℝ) * (dyadicHardyConstant * ‖s‖) := mul_le_mul_of_nonneg_left htn (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (dyadicHardyConstant * (4 * dyadicHardyConstant * ‖a‖)) := by
      gcongr
    _ = _ := by ring

/-- An actual nonnegative lp control sequence for ALL integer translations
in each dyadic interval, constructed from the actual dyadic bands. This
is the final sequence step before counting the fractional weights. -/
theorem exists_binaryControl_lp (C : V ≃ₗᵢ[ℝ] V) (v : V)
    (a : lp (fun _ : ℕ => ℝ) p) (ha : ∀ j, a j = dyadicBandMagnitude C v j) :
    ∃ b : lp (fun _ : ℕ => ℝ) p, (∀ j, 0 ≤ b j) ∧
      (∀ j k : ℕ, k < 2^(j + 1) → dyadicDecay^j * ‖isometryDifference C k v‖ ≤ b j) ∧
      ‖b‖ ≤ 2 * dyadicHardyConstant^3 * ‖a‖ := by
  have hr := dyadicDecay_pos
  obtain ⟨d, hd, hdn⟩ := exists_dyadic_first_lp C v a ha
  obtain ⟨b, hb, hbn⟩ := exists_geometric_prefix d dyadicDecay_pos.le dyadicDecay_lt_one
  have hd0 (j : ℕ) : 0 ≤ d j := by rw [hd]; unfold dyadicFirstMagnitude; positivity
  have hb0 (j : ℕ) : 0 ≤ b j := by
    rw [hb]
    exact add_nonneg (hd0 j) (sum_nonneg fun k _ => mul_nonneg (pow_nonneg dyadicDecay_pos.le _) (hd0 k))
  refine ⟨b, hb0, ?_, ?_⟩
  · intro j k hk
    have hm := mul_le_mul_of_nonneg_left (binary_displacement_bound C v j k hk)
      (pow_nonneg dyadicDecay_pos.le j)
    calc
      _ ≤ dyadicDecay^j * (∑ l ∈ range (j + 1), ‖isometryDifference C (2^l) v‖) := hm
      _ = b j := by
        rw [weighted_prefix_identity, hb]
        simp only [hd, dyadicFirstMagnitude]
  · have hK := dyadicHardyConstant_pos
    change ‖b‖ ≤ dyadicHardyConstant * ‖d‖ at hbn
    calc
      ‖b‖ ≤ dyadicHardyConstant * ‖d‖ := hbn
      _ ≤ dyadicHardyConstant * (2 * dyadicHardyConstant^2 * ‖a‖) :=
        mul_le_mul_of_nonneg_left hdn hK.le
      _ = _ := by ring

#print axioms exists_dyadic_second_lp
#print axioms exists_dyadic_first_lp
#print axioms exists_binaryControl_lp

end
end RicciVerification.BanachVertical
