module

public import RicciVerification.PointedMetricFamily
public import RicciVerification.PointedGrowingInjectivity
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative coefficients on the exact growing source chart S=n^32.
The sinc remainder is reused from the pinned TauCeti contributors'
Real.abs_sinc_sub_one_le (Apache-2.0, commit c7c4564a2d2b8569c6b0b754ab2de02515355909).
These are actual coefficient estimates; the full growing metric and
ambient-distance transfer remain separate proof obligations. -/
@[expose] public section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem growingCap_sufficient {n : ℕ} (hn : 2 ≤ n) : 16 ≤ growingCap n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 32
  norm_num at h
  exact (by norm_num : (16 : ℝ) ≤ 4294967296).trans h

 theorem growing_radial_scale_error {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    |PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q))-1| ≤
      ((n : ℝ)^58)⁻¹/6 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have hscale : (growingCap n)⁻¹*‖firstLinear p m q‖ ≤ ((n : ℝ)^29)⁻¹ := by
    calc
      _ ≤ (growingCap n)⁻¹*(n : ℝ)^3 :=
        mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (growingCap_pos hn).le)
      _ = _ := by dsimp only [growingCap]; field_simp [hnne] <;> ring
  have hscale0 : 0 ≤ (growingCap n)⁻¹*‖firstLinear p m q‖ :=
    mul_nonneg (inv_nonneg.mpr (growingCap_pos hn).le) (norm_nonneg _)
  have hsq : ((growingCap n)⁻¹*‖firstLinear p m q‖)^2 ≤ ((n : ℝ)^58)⁻¹ := by
    calc
      _ ≤ (((n : ℝ)^29)⁻¹)^2 := pow_le_pow_left₀ hscale0 hscale 2
      _ = _ := by field_simp [hnne] <;> ring
  rw [PoleRegularity.radialScale_eq_sinc]
  change |Real.sinc ((Compact.κ (growingCap n))^2*‖firstLinear p m q‖)-1| ≤ _
  rw [Compact.κ_square (growingCap_pos hn)]
  exact (Real.abs_sinc_sub_one_le _).trans
    (div_le_div_of_nonneg_right hsq (by norm_num))

 theorem growing_radial_scale_bounds {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    (5/6 : ℝ) ≤ PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q)) ∧
      PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q)) ≤ 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)
  have hpow : (1 : ℝ) ≤ (n : ℝ)^58 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn1 58
    norm_num at h
    exact h
  have hi : ((n : ℝ)^58)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one (pow_pos hn0 58)).2 hpow
  have he := (abs_le.mp (growing_radial_scale_error hn q hq)).1
  refine ⟨by linarith,?_⟩
  rw [PoleRegularity.radialScale_eq_sinc]
  exact Real.sinc_le_one _

 theorem growing_hopf_Q_bounds {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖horizontalLinear p m q‖ ≤ (n : ℝ)^4) :
    1 ≤ hopfQ (Compact.κ (growingCap n),q) ∧
      hopfQ (Compact.κ (growingCap n),q) ≤ 1+((n : ℝ)^8)⁻¹ := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hk : 0 < Compact.κ (growingCap n) := Compact.κ_pos (growingCap_pos hn)
  have hsq : ‖horizontalLinear p m q‖^2 ≤ (n : ℝ)^8 := by
    calc
      _ ≤ ((n : ℝ)^4)^2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
      _ = _ := by ring
  constructor
  · change 1 ≤ 1+Compact.κ (growingCap n)*‖horizontalLinear p m q‖^2
    exact le_add_of_nonneg_right (mul_nonneg hk.le (sq_nonneg _))
  · change 1+Compact.κ (growingCap n)*‖horizontalLinear p m q‖^2 ≤ 1+((n : ℝ)^8)⁻¹
    apply add_le_add_right
    calc
      _ ≤ Compact.κ (growingCap n)*(n : ℝ)^8 := mul_le_mul_of_nonneg_left hsq hk.le
      _ = _ := by rw [growingCap_kappa hn]; field_simp [hn0.ne'] <;> ring

#print axioms growingCap_sufficient
#print axioms growing_radial_scale_error
#print axioms growing_radial_scale_bounds
#print axioms growing_hopf_Q_bounds

end
end RicciVerification.Pointed
