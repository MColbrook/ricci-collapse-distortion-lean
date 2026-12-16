/-
The scalar Clarkson argument is adapted from the Tau Ceti contributors'
`Analysis/InnerProductSpace/Clarkson.lean`, theorem
`TauCeti.norm_add_rpow_add_norm_sub_rpow_le`, pinned revision
c7c4564a2d2b8569c6b0b754ab2de02515355909, Copyright (c) 2026,
Apache-2.0. Here only the real nonnegative specialization is needed.
-/
module

public import RicciVerification.UniformConvexityPower
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! From the source's power modulus to a global power-convex midpoint
potential. No martingale or vertical inequality is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped NNReal
namespace RicciVerification.BanachVertical
noncomputable section

/-- The nonnegative real scalar Clarkson inequality, proved by the checked
power mean inequalities and the elementary parallelogram identity. -/
theorem real_clarkson {q R A : ℝ} (hq : 2 ≤ q) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    |R + A|^q + |R - A|^q ≤ (2 : ℝ)^(q - 1) * (R^q + A^q) := by
  have hr : 1 ≤ q / 2 := by linarith
  have hsq (t : ℝ) : (|t|^2)^(q / 2) = |t|^q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
    congr 1
    ring
  have hpar : |R + A|^2 + |R - A|^2 = 2 * (R^2 + A^2) := by rw [sq_abs, sq_abs]; ring
  calc
    _ = (|R + A|^2)^(q / 2) + (|R - A|^2)^(q / 2) := by rw [hsq, hsq]
    _ ≤ (|R + A|^2 + |R - A|^2)^(q / 2) :=
      Real.add_rpow_le_rpow_add (by positivity) (by positivity) hr
    _ = (2 : ℝ)^(q / 2) * (R^2 + A^2)^(q / 2) := by
      rw [hpar, Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ)^(q / 2) * ((2 : ℝ)^(q / 2 - 1) * ((R^2)^(q / 2) + (A^2)^(q / 2))) := by
      gcongr
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
        (⟨R^2, sq_nonneg R⟩ : ℝ≥0) (⟨A^2, sq_nonneg A⟩ : ℝ≥0) hr
    _ = _ := by
      have hsR : (R^2)^(q / 2) = R^q := by simpa only [abs_of_nonneg hR] using hsq R
      have hsA : (A^2)^(q / 2) = A^q := by simpa only [abs_of_nonneg hA] using hsq A
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsR, hsA]
      congr 1
      ring

theorem real_midpoint_clarkson {q R A : ℝ} (hq : 2 ≤ q)
    (hA : 0 ≤ A) (hAR : A ≤ R) :
    ((R + A) / 2)^q + ((R - A) / 2)^q ≤ (R^q + A^q) / 2 := by
  have hR : 0 ≤ R := hA.trans hAR
  have hb := real_clarkson hq hR hA
  rw [abs_of_nonneg (by positivity : 0 ≤ R + A), abs_of_nonneg (sub_nonneg.mpr hAR)] at hb
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q
  have hratio : (2 : ℝ)^(q - 1) / (2 : ℝ)^q = 1 / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    field_simp [hp.ne']
  rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (sub_nonneg.mpr hAR) (by norm_num)]
  have hd := div_le_div_of_nonneg_right hb hp.le
  have he : ((2 : ℝ)^(q - 1) * (R^q + A^q)) / (2 : ℝ)^q = (R^q + A^q) / 2 := by
    calc
      _ = ((2 : ℝ)^(q - 1) / (2 : ℝ)^q) * (R^q + A^q) := by ring
      _ = (1 / 2 : ℝ) * (R^q + A^q) := by rw [hratio]
      _ = _ := by ring
  rw [add_div, he] at hd
  exact hd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem powerConvexity_weighted_unit {q κ R A : ℝ}
    (h : HasPowerConvexity E q κ) (hA : 0 ≤ A) (hAR : A ≤ R)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖R • u + A • v‖ ≤ R + A - 2 * A * κ * ‖u - v‖^q := by
  have hid : (R - A) • u + A • (u + v) = R • u + A • v := by module
  have hb := norm_add_le ((R - A) • u) (A • (u + v))
  rw [hid, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hAR),
    Real.norm_of_nonneg hA, hu, mul_one] at hb
  have hc := mul_le_mul_of_nonneg_left (h u v hu hv) hA
  nlinarith

theorem weighted_unit_difference_bound {R A : ℝ} (hA : 0 ≤ A) (hAR : A ≤ R)
    (u v : E) (hv : ‖v‖ = 1) :
    ‖R • u - A • v‖ ≤ R * ‖u - v‖ + (R - A) := by
  have hR : 0 ≤ R := hA.trans hAR
  have hid : R • (u - v) + (R - A) • v = R • u - A • v := by module
  have hb := norm_add_le (R • (u - v)) ((R - A) • v)
  rw [hid, norm_smul, norm_smul, Real.norm_of_nonneg hR,
    Real.norm_of_nonneg (sub_nonneg.mpr hAR), hv, mul_one] at hb
  exact hb

#print axioms real_clarkson
#print axioms real_midpoint_clarkson
#print axioms powerConvexity_weighted_unit
#print axioms weighted_unit_difference_bound

end
end RicciVerification.BanachVertical
