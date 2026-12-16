module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quantitative norm inequalities from the paper's actual power-type
unit-sphere modulus assumption. These are inputs towards the general
uniformly convex vertical inequality, not an assumed martingale cotype
or Poincare conclusion. Normalization, real powers and ordered algebra
reuse pinned Mathlib (Apache-2.0). -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.BanachVertical
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise unit-sphere form of `δ_E(ε)≥κ ε^q`. -/
def HasPowerConvexity (q κ : ℝ) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → κ * ‖x - y‖^q ≤ 1 - ‖x + y‖ / 2

theorem hasPowerConvexity_iff_thresholds {q κ : ℝ} (hq : 0 ≤ q) (hκ : 0 ≤ κ) :
    HasPowerConvexity E q κ ↔
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 → ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
        ε ≤ ‖x - y‖ → κ * ε^q ≤ 1 - ‖x + y‖ / 2 := by
  constructor
  · intro h ε hε _ x y hx hy hxy
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε hxy hq) hκ).trans (h x y hx hy)
  · intro h x y hx hy
    have hb : ‖x - y‖ ≤ 2 := by have ht := norm_sub_le x y; linarith
    exact h ‖x - y‖ (norm_nonneg _) hb x y hx hy le_rfl

theorem powerConvexity_equal_norm_scaled {q κ : ℝ} (hq : 0 < q)
    (h : HasPowerConvexity E q κ) (x y : E) (hxy : ‖x‖ = ‖y‖) :
    κ * ‖x - y‖^q ≤ ‖x‖^(q - 1) * (‖x‖ - ‖x + y‖ / 2) := by
  by_cases hx0 : ‖x‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp hx0
    have hy : y = 0 := norm_eq_zero.mp (hxy.symm.trans hx0)
    simp [hx, hy, Real.zero_rpow hq.ne']
  have hx : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
  let u := ‖x‖⁻¹ • x
  let v := ‖x‖⁻¹ • y
  have hinv : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg hinv, inv_mul_cancel₀ hx0]
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg hinv, ← hxy, inv_mul_cancel₀ hx0]
  have hsub : ‖u - v‖ = ‖x - y‖ / ‖x‖ := by
    dsimp [u, v]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hinv]
    ring
  have hadd : ‖u + v‖ = ‖x + y‖ / ‖x‖ := by
    dsimp [u, v]
    rw [← smul_add, norm_smul, Real.norm_of_nonneg hinv]
    ring
  have hn := h u v hu hv
  rw [hsub, hadd, Real.div_rpow (norm_nonneg _) (norm_nonneg _)] at hn
  have hp := Real.rpow_pos_of_pos hx q
  have hm := mul_le_mul_of_nonneg_right hn hp.le
  calc
    _ = (κ * (‖x - y‖^q / ‖x‖^q)) * ‖x‖^q := by field_simp [hp.ne']
    _ ≤ (1 - (‖x + y‖ / ‖x‖) / 2) * ‖x‖^q := hm
    _ = _ := by
      rw [Real.rpow_sub hx, Real.rpow_one]
      field_simp [hx0]
      <;> ring

theorem rpow_secant_lower {R M q : ℝ} (hM : 0 ≤ M) (hMR : M ≤ R) (hq : 1 ≤ q) :
    R^(q - 1) * (R - M) ≤ R^q - M^q := by
  have hR : 0 ≤ R := hM.trans hMR
  by_cases hR0 : R = 0
  · have hM0 : M = 0 := by linarith
    simp [hR0, hM0]
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  have hquot0 : 0 ≤ M / R := div_nonneg hM hR
  have hquot1 : M / R ≤ 1 := (div_le_one hRp).mpr hMR
  have hb := Real.rpow_le_self_of_le_one hquot0 hquot1 hq
  rw [Real.div_rpow hM hR] at hb
  have hp := Real.rpow_pos_of_pos hRp q
  have hm := mul_le_mul_of_nonneg_right hb hp.le
  have hscaled : M^q ≤ M * R^(q - 1) := by
    calc
      _ = (M^q / R^q) * R^q := by field_simp [hp.ne']
      _ ≤ (M / R) * R^q := hm
      _ = _ := by rw [Real.rpow_sub hRp, Real.rpow_one]; ring
  have he : R^(q - 1) * R = R^q := by
    rw [Real.rpow_sub hRp, Real.rpow_one]
    field_simp [hR0]
  nlinarith

theorem powerConvexity_equal_norm_midpoint {q κ : ℝ} (hq : 1 ≤ q)
    (h : HasPowerConvexity E q κ) (x y : E) (hxy : ‖x‖ = ‖y‖) :
    (‖x + y‖ / 2)^q + κ * ‖x - y‖^q ≤ (‖x‖^q + ‖y‖^q) / 2 := by
  have hM : 0 ≤ ‖x + y‖ / 2 := by positivity
  have hMR : ‖x + y‖ / 2 ≤ ‖x‖ := by have hb := norm_add_le x y; linarith
  have hc := powerConvexity_equal_norm_scaled E (by linarith : 0 < q) h x y hxy
  have hs := rpow_secant_lower hM hMR hq
  rw [← hxy]
  linarith

#print axioms hasPowerConvexity_iff_thresholds
#print axioms powerConvexity_equal_norm_scaled
#print axioms rpow_secant_lower
#print axioms powerConvexity_equal_norm_midpoint

end
end RicciVerification.BanachVertical
