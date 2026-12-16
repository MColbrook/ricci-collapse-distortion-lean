module

public import RicciVerification.BanachVerticalIsometryAlgebra
public import RicciVerification.BanachVerticalLatticeAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual Heisenberg dyadic-band estimates in arbitrary Banach lp.
All central averages are concrete finite sums; the horizontal-to-central
conversion uses the already constructed actual signed word. The analytic
q-gap bound is proved from the original source power modulus. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section
open RicciVerification.Lattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual central band at scale t is bounded by sqrt(t) times the
actual smoothed horizontal differences. No Poincare estimate is a hypothesis. -/
theorem heisenberg_isometryBand_norm_bound
    (ρ : Point 1 →* (V ≃ₗᵢ[ℝ] V)) (v : V) (t : ℕ) (ht : 1 ≤ t) :
    ‖isometryBand (ρ (central 1 1)) t v‖ ≤ 5 * Real.sqrt (t : ℝ) *
      (‖smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.xPos (0 : Fin 1)).value v - v)‖ +
        ‖smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.yPos (0 : Fin 1)).value v - v)‖) := by
  let C := ρ (central 1 1)
  let w := smoothedIsometryGap C t v
  have hCpow : C^t = ρ (central 1 (t : ℤ)) := by
    dsimp [C]
    rw [← map_pow, source_central_pow, mul_one]
  have hcinv : ((C⁻¹)^t) = ρ ((central 1 (t : ℤ))⁻¹) := by
    rw [inv_pow, hCpow, ← map_inv]
  have hdelta (s : Letter 1) : ‖ρ s.value w - w‖ =
      ‖smoothedIsometryGap C t (ρ s.value v - v)‖ := by
    have hc : Commute (ρ s.value) C := representation_central_commute ρ s.value 1
    dsimp [w]
    rw [smoothedIsometryGap_map_commute hc, smoothedIsometryGap_sub]
  have hfactor : ‖isometryBand C t v‖ =
      (1 / 4 : ℝ) * ‖ρ (central 1 (t : ℤ)) w - w‖ := by
    rw [isometryBand_eq_smoothedGap_difference C (by omega) v, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hcinv,
      norm_sub_rev, representation_inv_displacement_eq]
  have hw := heisenberg_central_displacement_sqrt_bound ρ w t ht
  rw [hdelta, hdelta] at hw
  change ‖isometryBand C t v‖ ≤ _
  rw [hfactor]
  have hscaled := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hr : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
  have hx : 0 ≤ ‖smoothedIsometryGap C t (ρ (Letter.xPos (0 : Fin 1)).value v - v)‖ := norm_nonneg _
  have hy : 0 ≤ ‖smoothedIsometryGap C t (ρ (Letter.yPos (0 : Fin 1)).value v - v)‖ := norm_nonneg _
  nlinarith

lemma two_term_power_bound {q a b : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b)^q ≤ (2 : ℝ)^(q - 1) * (a^q + b^q) := by
  have hc := real_clarkson hq ha hb
  rw [abs_of_nonneg (add_nonneg ha hb)] at hc
  nlinarith [Real.rpow_nonneg (abs_nonneg (a - b)) q]

def bandPowerConstant (q : ℝ) : ℝ := (5 : ℝ)^q * (2 : ℝ)^(q - 1)

/-- Exact normalized q-power version of the genuine band estimate. -/
theorem heisenberg_isometryBand_power_bound {q : ℝ} (hq : 2 ≤ q)
    (ρ : Point 1 →* (V ≃ₗᵢ[ℝ] V)) (v : V) (t : ℕ) (ht : 1 ≤ t) :
    (‖isometryBand (ρ (central 1 1)) t v‖ / Real.sqrt (t : ℝ))^q ≤ bandPowerConstant q *
      (‖smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.xPos (0 : Fin 1)).value v - v)‖^q +
        ‖smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.yPos (0 : Fin 1)).value v - v)‖^q) := by
  have hroot : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < t by omega))
  have hb := heisenberg_isometryBand_norm_bound ρ v t ht
  have hdiv : ‖isometryBand (ρ (central 1 1)) t v‖ / Real.sqrt (t : ℝ) ≤
      5 * (‖smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.xPos (0 : Fin 1)).value v - v)‖ +
        ‖smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.yPos (0 : Fin 1)).value v - v)‖) := by
    apply (div_le_iff₀ hroot).mpr
    nlinarith
  have hpow := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hroot.le) hdiv (by linarith : 0 ≤ q)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  have htwo := two_term_power_bound hq
    (norm_nonneg (smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.xPos (0 : Fin 1)).value v - v)))
    (norm_nonneg (smoothedIsometryGap (ρ (central 1 1)) t (ρ (Letter.yPos (0 : Fin 1)).value v - v)))
  exact hpow.trans (by
    unfold bandPowerConstant
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htwo
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) q))

/-- Complete finite-horizon weighted central-band q-energy on the actual
source integer Heisenberg group, from the exact source power modulus and
with an explicit constant. The remaining fractional-energy conversion is
not included in this theorem. -/
theorem source_lp_dyadic_band_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q κ : ℝ} (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (v : lp (fun _ : Point 1 => E) (ENNReal.ofReal q)) (N : ℕ) :
    powerConvexityConstant q κ *
      (∑ j ∈ range N, (‖isometryBand (rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (central 1 1)) (2^j) v‖ /
        Real.sqrt ((2^j : ℕ) : ℝ))^q) ≤ bandPowerConstant q *
      (‖rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.xPos (0 : Fin 1)).value v - v‖^q +
        ‖rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.yPos (0 : Fin 1)).value v - v‖^q) := by
  let C := rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (central 1 1)
  let vx := rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.xPos (0 : Fin 1)).value v - v
  let vy := rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q) (Letter.yPos (0 : Fin 1)).value v - v
  have hsum := sum_le_sum (s := range N) fun j hj =>
    heisenberg_isometryBand_power_bound hq (rightRegular (G := Point 1) (E := E) (ENNReal.ofReal q)) v (2^j) (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^j))
  have hx := source_lp_dyadic_smoothed_gap_bound hq hκ h C vx N
  have hy := source_lp_dyadic_smoothed_gap_bound hq hκ h C vy N
  have hc := powerConvexityConstant_pos (q := q) hκ
  have hB : 0 ≤ bandPowerConstant q := by unfold bandPowerConstant; positivity
  have hm := mul_le_mul_of_nonneg_left hsum hc.le
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hm
  change powerConvexityConstant q κ * _ ≤
    powerConvexityConstant q κ * (bandPowerConstant q *
      ((∑ j ∈ range N, ‖smoothedIsometryGap C (2^j) vx‖^q) +
        ∑ j ∈ range N, ‖smoothedIsometryGap C (2^j) vy‖^q)) at hm
  have hh := mul_le_mul_of_nonneg_left (add_le_add hx hy) hB
  nlinarith

#print axioms heisenberg_isometryBand_norm_bound
#print axioms heisenberg_isometryBand_power_bound
#print axioms source_lp_dyadic_band_bound

end
end RicciVerification.BanachVertical
