module

public import RicciVerification.BanachVerticalBands
public import RicciVerification.BanachVerticalFractional

/-! The genuine global vertical-versus-horizontal inequality for the
actual integer Heisenberg group and arbitrary source power-convex Banach
targets. This route uses proved finite averages and weighted Hardy tools,
not an assumed literature theorem, spectral statement, or Poisson bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section
open RicciVerification.Lattice

def verticalPowerConstant (q κ : ℝ) : ℝ :=
  ((2 * dyadicHardyConstant^3)^q * bandPowerConstant q) / powerConvexityConstant q κ

theorem verticalPowerConstant_pos {q κ : ℝ} (hκ : 0 < κ) : 0 < verticalPowerConstant q κ := by
  have hK := dyadicHardyConstant_pos
  have hc := powerConvexityConstant_pos (q := q) hκ
  unfold verticalPowerConstant bandPowerConstant
  positivity

lemma dyadicBandMagnitude_eq_div_sqrt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℕ) :
    dyadicBandMagnitude C v j = ‖isometryBand C (2^j) v‖ / Real.sqrt ((2^j : ℕ) : ℝ) := by
  unfold dyadicBandMagnitude
  rw [dyadicDecay_pow_eq_inv_sqrt_two_pow]
  ring

/-- Genuine full weighted vertical inequality on the actual source lp
regular action. All positive central translations occur, and their series
is proved summable. The constant depends only on the source q and κ. -/
theorem source_lp_vertical_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q κ : ℝ} (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    [Fact (1 ≤ ENNReal.ofReal q)] (v : lp (fun _ : Point 1 => E) (ENNReal.ofReal q)) :
    Summable (fun k : ℕ =>
      ‖isometryDifference (rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (central 1 1)) (k + 1) v‖^q /
        ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ∧
    (∑' k : ℕ,
      ‖isometryDifference (rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (central 1 1)) (k + 1) v‖^q /
        ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ≤ verticalPowerConstant q κ *
      (‖rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.xPos (0 : Fin 1)).value v - v‖^q +
        ‖rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.yPos (0 : Fin 1)).value v - v‖^q) := by
  let C := rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (central 1 1)
  let vx := rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.xPos (0 : Fin 1)).value v - v
  let vy := rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.yPos (0 : Fin 1)).value v - v
  let a : ℕ → ℝ := fun j => dyadicBandMagnitude C v j
  let H : ℝ := bandPowerConstant q * (‖vx‖^q + ‖vy‖^q)
  have hq0 : 0 < q := by linarith
  have hp : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hpr : 0 < (ENNReal.ofReal q).toReal := by simpa only [hp] using hq0
  have hc := powerConvexityConstant_pos (q := q) hκ
  have hr := dyadicDecay_pos
  have ha0 (j : ℕ) : 0 ≤ a j := by dsimp [a, dyadicBandMagnitude]; positivity
  have hfinite (N : ℕ) : powerConvexityConstant q κ * (∑ j ∈ range N, (a j)^q) ≤ H := by
    have hb := source_lp_dyadic_band_bound hq hκ h v N
    simpa only [a, dyadicBandMagnitude_eq_div_sqrt, C, vx, vy, H] using hb
  have hbound (N : ℕ) : (∑ j ∈ range N, (a j)^q) ≤ H / powerConvexityConstant q κ := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hfinite N
  have hsum : Summable (fun j => (a j)^q) :=
    summable_of_sum_range_le (fun j => Real.rpow_nonneg (ha0 j) q) hbound
  have hmem : Memℓp a (ENNReal.ofReal q) := by
    apply (memℓp_gen_iff hpr).mpr
    have he : (fun j => ‖a j‖^(ENNReal.ofReal q).toReal) = (fun j => (a j)^q) := by
      funext j
      rw [Real.norm_of_nonneg (ha0 j), hp]
    rw [he]
    exact hsum
  let A : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q) := ⟨a, hmem⟩
  have hAnorm : ‖A‖^q ≤ H / powerConvexityConstant q κ := by
    have he := lp.norm_rpow_eq_tsum hpr A
    rw [hp] at he
    rw [he]
    calc
      _ = ∑' j, (a j)^q := tsum_congr fun j => by
        change ‖a j‖^q = _
        rw [Real.norm_of_nonneg (ha0 j)]
      _ ≤ _ := hsum.tsum_le_of_sum_range_le hbound
  obtain ⟨hs, henergy⟩ := fractionalEnergy_le_dyadicBands hq0 hp C v A (fun j => rfl)
  refine ⟨hs, henergy.trans ?_⟩
  have hK : 0 ≤ (2 * dyadicHardyConstant^3)^q := by have := dyadicHardyConstant_pos; positivity
  calc
    _ ≤ (2 * dyadicHardyConstant^3)^q * (H / powerConvexityConstant q κ) :=
      mul_le_mul_of_nonneg_left hAnorm hK
    _ = _ := by unfold H verticalPowerConstant; ring

/-- Full genuine global vertical inequality for every finitely supported
map on the actual integer Heisenberg group, every Banach target satisfying
the exact source unit-sphere power modulus, and every q>=2. No Poincare or
spectral conclusion is among the assumptions. -/
theorem source_banach_vertical_inequality {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ) (f : Point 1 →₀ E) :
    Summable (fun k : ℕ =>
      (∑' g : Point 1, ‖f (g * central 1 ((k + 1 : ℕ) : ℤ)) - f g‖^q) /
        ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ∧
    (∑' k : ℕ,
      (∑' g : Point 1, ‖f (g * central 1 ((k + 1 : ℕ) : ℤ)) - f g‖^q) /
        ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ≤ verticalPowerConstant q κ *
      ((∑' g : Point 1, ‖f (g * (Letter.xPos (0 : Fin 1)).value) - f g‖^q) +
        (∑' g : Point 1, ‖f (g * (Letter.yPos (0 : Fin 1)).value) - f g‖^q)) := by
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ q by linarith)
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp1⟩
  let p := ENNReal.ofReal q
  let v : lp (fun _ : Point 1 => E) p := Finsupp.toLp p f
  let C := rightRegular (G := Point 1) (E := E) p (central 1 1)
  have hp : p.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hpr : 0 < p.toReal := by simpa only [hp] using hq0
  have hinner (g : Point 1) : ‖rightRegular (G := Point 1) (E := E) p g v - v‖^q =
      ∑' x : Point 1, ‖f (x * g) - f x‖^q := by
    have hn := rightRegular_displacement_power_eq_sum (E := E) p hpr g v
    simpa only [hp, v, Finsupp.toLp_apply] using hn
  have hCpow (n : ℕ) : C^n = rightRegular (G := Point 1) (E := E) p (central 1 (n : ℤ)) := by
    dsimp [C]
    rw [← map_pow, source_central_pow, mul_one]
  have hdiff (n : ℕ) : ‖isometryDifference C n v‖^q =
      ∑' x : Point 1, ‖f (x * central 1 (n : ℤ)) - f x‖^q := by
    unfold isometryDifference
    rw [hCpow]
    exact hinner _
  obtain ⟨hs, he⟩ := source_lp_vertical_inequality hq hκ h v
  change Summable (fun k : ℕ => ‖isometryDifference C (k + 1) v‖^q /
    ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) at hs
  change (∑' k : ℕ, ‖isometryDifference C (k + 1) v‖^q /
    ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ≤ _ at he
  simp_rw [hdiff] at hs he
  rw [hinner, hinner] at he
  exact ⟨hs, he⟩

#print axioms verticalPowerConstant_pos
#print axioms source_lp_vertical_inequality
#print axioms source_banach_vertical_inequality

end
end RicciVerification.BanachVertical
