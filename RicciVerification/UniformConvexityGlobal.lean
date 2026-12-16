module

public import RicciVerification.UniformConvexityMidpoint
import Mathlib.Tactic.Positivity

/-! A genuine global power-convex midpoint potential from exactly the
source's unit-sphere power modulus, with an explicit positive constant
that depends only on `q,κ`. This is a quantitative input to martingale
cotype; it does not assert a vertical Poincare inequality. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace RicciVerification.BanachVertical
noncomputable section

def powerConvexityConstant (q κ : ℝ) : ℝ := min 1 κ / (2 * (4 : ℝ)^q)

theorem powerConvexityConstant_pos {q κ : ℝ} (hκ : 0 < κ) :
    0 < powerConvexityConstant q κ := by
  unfold powerConvexityConstant
  exact div_pos (lt_min zero_lt_one hκ) (by positivity)

theorem balanced_gain_identity {R D q κ : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    (R / 2)^(q - 1) * (R / 4) * κ * (D / (2 * R))^q =
      (κ / (2 * (4 : ℝ)^q)) * D^q := by
  have h2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q
  have hRp := Real.rpow_pos_of_pos hR q
  have h4 : (4 : ℝ)^q = (2 : ℝ)^q * (2 : ℝ)^q := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  rw [Real.div_rpow hR.le (by norm_num), Real.div_rpow hD (by positivity),
    Real.mul_rpow (by norm_num) hR.le,
    Real.rpow_sub hR, Real.rpow_one,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, h4]
  field_simp [hR.ne', h2.ne', hRp.ne']
  <;> ring

theorem balanced_power_gain {R A D M N d q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 ≤ κ) (hR : 0 < R) (hD : 0 ≤ D)
    (hA : R / 4 ≤ A) (hM : R / 2 ≤ M) (hN : 0 ≤ N) (hNM : N ≤ M)
    (hd : D / (2 * R) ≤ d) (hloss : A * κ * d^q ≤ M - N) :
    (κ / (2 * (4 : ℝ)^q)) * D^q ≤ M^q - N^q := by
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ R / 4).trans hA
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ R / 2).trans hM
  have hd0 : 0 ≤ d := (div_nonneg hD (by positivity)).trans hd
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hbase : (R / 2)^(q - 1) * (R / 4) * κ * (D / (2 * R))^q ≤
      M^(q - 1) * (A * κ * d^q) := by
    have hpM := Real.rpow_le_rpow (by positivity : 0 ≤ R / 2) hM hq1
    have hpd := Real.rpow_le_rpow (div_nonneg hD (by positivity)) hd hq0
    have hMA := mul_le_mul hpM hA (by positivity : 0 ≤ R / 4)
      (Real.rpow_nonneg hM0 (q - 1))
    have hκP := mul_le_mul_of_nonneg_right hMA hκ
    have hAll := mul_le_mul hκP hpd
      (Real.rpow_nonneg (div_nonneg hD (by positivity : 0 ≤ 2 * R)) q)
      (by positivity : 0 ≤ M^(q - 1) * A * κ)
    simpa only [mul_assoc] using hAll
  rw [balanced_gain_identity hR hD] at hbase
  exact hbase.trans ((mul_le_mul_of_nonneg_left hloss (Real.rpow_nonneg hM0 _)).trans
    (rpow_secant_lower hN hNM (by linarith)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The midpoint potential used for the genuine martingale cotype proof.
It is derived, not included in the power-modulus hypothesis. -/
theorem powerConvexity_global_midpoint {q κ : ℝ} (hq : 2 ≤ q) (hκ : 0 < κ)
    (h : HasPowerConvexity E q κ) (x y : E) :
    (‖x + y‖ / 2)^q + powerConvexityConstant q κ * ‖x - y‖^q ≤
      (‖x‖^q + ‖y‖^q) / 2 := by
  have hq0 : 0 ≤ q := by linarith
  have hden : 0 < 2 * (4 : ℝ)^q := by positivity
  have key (x y : E) (hAR : ‖y‖ ≤ ‖x‖) :
      (‖x + y‖ / 2)^q + powerConvexityConstant q κ * ‖x - y‖^q ≤
        (‖x‖^q + ‖y‖^q) / 2 := by
    let R := ‖x‖
    let A := ‖y‖
    let D := ‖x - y‖
    let M := (R + A) / 2
    let N := ‖x + y‖ / 2
    have hR0 : 0 ≤ R := norm_nonneg _
    have hA0 : 0 ≤ A := norm_nonneg _
    have hD0 : 0 ≤ D := norm_nonneg _
    have hN0 : 0 ≤ N := by dsimp [N]; positivity
    have hNM : N ≤ M := by dsimp [N, M, R, A]; linarith [norm_add_le x y]
    have hDRA : D ≤ R + A := norm_sub_le x y
    have hAR' : A ≤ R := hAR
    have hmean := real_midpoint_clarkson hq hA0 hAR'
    change M^q + ((R - A) / 2)^q ≤ (R^q + A^q) / 2 at hmean
    have hMN := Real.rpow_le_rpow hN0 hNM hq0
    change N^q + powerConvexityConstant q κ * D^q ≤ (R^q + A^q) / 2
    by_cases hsmall : D ≤ 2 * (R - A)
    · have hD4 : D / 4 ≤ (R - A) / 2 := by linarith
      have hp := Real.rpow_le_rpow (div_nonneg hD0 (by norm_num)) hD4 hq0
      have hc : powerConvexityConstant q κ ≤ 1 / (4 : ℝ)^q := by
        unfold powerConvexityConstant
        apply (div_le_div_iff₀ hden (Real.rpow_pos_of_pos (by norm_num) q)).mpr
        nlinarith [min_le_left (1 : ℝ) κ, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) q]
      have hcp := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hD0 q)
      have hid : (1 / (4 : ℝ)^q) * D^q = (D / 4)^q := by
        rw [Real.div_rpow hD0 (by norm_num)]
        ring
      rw [hid] at hcp
      linarith
    · have hlarge : 2 * (R - A) < D := lt_of_not_ge hsmall
      have hR : 0 < R := by nlinarith
      have hA : 0 < A := by linarith
      let u := R⁻¹ • x
      let v := A⁻¹ • y
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        change R⁻¹ * R = 1
        exact inv_mul_cancel₀ hR.ne'
      have hv : ‖v‖ = 1 := by
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
        change A⁻¹ * A = 1
        exact inv_mul_cancel₀ hA.ne'
      have hxu : R • u = x := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      have hyv : A • v = y := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
      have hw := powerConvexity_weighted_unit h hA.le hAR' u v hu hv
      rw [hxu, hyv] at hw
      have hd := weighted_unit_difference_bound hA.le hAR' u v hv
      rw [hxu, hyv] at hd
      have hsep : D / (2 * R) ≤ ‖u - v‖ := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
        change D ≤ R * ‖u - v‖ + (R - A) at hd
        nlinarith
      have hloss : A * κ * ‖u - v‖^q ≤ M - N := by dsimp [M, N]; linarith
      have hgain := balanced_power_gain hq hκ.le hR hD0
        (show R / 4 ≤ A by linarith) (show R / 2 ≤ M by dsimp [M]; linarith)
        hN0 hNM hsep hloss
      have hc : powerConvexityConstant q κ * D^q ≤ (κ / (2 * (4 : ℝ)^q)) * D^q := by
        unfold powerConvexityConstant
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right (1 : ℝ) κ) hden.le)
          (Real.rpow_nonneg hD0 _)
      have hpower : 0 ≤ ((R - A) / 2)^q := Real.rpow_nonneg (by positivity) _
      linarith
  rcases le_total ‖y‖ ‖x‖ with hxy | hyx
  · exact key x y hxy
  · have hb := key y x hyx
    simpa only [add_comm y x, norm_sub_rev, add_comm (‖y‖^q)] using hb

#print axioms powerConvexityConstant_pos
#print axioms balanced_gain_identity
#print axioms balanced_power_gain
#print axioms powerConvexity_global_midpoint

end
end RicciVerification.BanachVertical
