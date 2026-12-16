module

public import RicciVerification.Definitions

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The original scalar warping functions

These are exactly the real functions in equation (2.1) of
`ricci-collapse-and-distortion.tex`, lines 135--141, with the auxiliary
variables used in its Ricci calculation. These results concern scalar
functions and their derivatives; no result identifies a scalar expression
with the Ricci tensor of a Riemannian metric.

The logarithm and real-power derivative proofs are reused from Mathlib
(Apache-2.0): the source headers credit Chris Hughes, Abhimanyu Pallavi
Sudhir, Jean Lo, Calle Sönne, Sébastien Gouëzel and Rémy Degenne.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace RicciVerification

noncomputable section

theorem paperU_ge_one (r : ℝ) : 1 ≤ paperU r := by
  dsimp [paperU]
  nlinarith [sq_nonneg r]

theorem paperU_pos (r : ℝ) : 0 < paperU r :=
  lt_of_lt_of_le zero_lt_one (paperU_ge_one r)

theorem paperL_ge_hundred (r : ℝ) : 100 ≤ paperL r := by
  have hlog := Real.log_nonneg (paperU_ge_one r)
  dsimp [paperL]
  linarith

theorem paperL_pos (r : ℝ) : 0 < paperL r := by
  have h := paperL_ge_hundred r
  linarith

theorem paperV_nonneg (r : ℝ) : 0 ≤ paperV r :=
  div_nonneg (sq_nonneg r) (paperU_pos r).le

theorem paperV_lt_one (r : ℝ) : paperV r < 1 := by
  apply (div_lt_iff₀ (paperU_pos r)).mpr
  dsimp [paperU]
  nlinarith

theorem paperV_mem_Ico (r : ℝ) : paperV r ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨paperV_nonneg r, paperV_lt_one r⟩

theorem paperA_pos (r : ℝ) : 0 < paperA r :=
  Real.rpow_pos_of_pos (paperL_pos r) _

theorem paperB_pos (r : ℝ) : 0 < paperB r := by
  dsimp [paperB]
  exact mul_pos (by norm_num)
    (mul_pos (Real.rpow_pos_of_pos (paperU_pos r) _)
      (Real.rpow_pos_of_pos (paperL_pos r) _))

theorem paperF_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ paperF r :=
  mul_nonneg hr (Real.rpow_pos_of_pos (paperU_pos r) _).le

theorem paperF_pos {r : ℝ} (hr : 0 < r) : 0 < paperF r :=
  mul_pos hr (Real.rpow_pos_of_pos (paperU_pos r) _)

theorem paperEta_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ paperEta r :=
  div_nonneg hr (paperU_pos r).le

theorem paperU_hasDerivAt (r : ℝ) : HasDerivAt paperU (2 * r) r := by
  convert (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).pow 2) using 1
  · funext s
    rfl
  · simp

theorem paperL_hasDerivAt (r : ℝ) :
    HasDerivAt paperL (2 * r / paperU r) r := by
  convert (hasDerivAt_const r (100 : ℝ)).add
    ((paperU_hasDerivAt r).log (paperU_pos r).ne') using 1
  · funext s
    rfl
  · ring

/-- Positive-base real-power differentiation, in factored form. -/
theorem hasDerivAt_positive_rpow {g : ℝ → ℝ} {r d : ℝ}
    (hg : HasDerivAt g d r) (hpos : 0 < g r) (c : ℝ) :
    HasDerivAt (fun s => g s ^ c) ((d * c / g r) * g r ^ c) r := by
  convert hg.rpow_const (p := c) (Or.inl hpos.ne') using 1
  rw [Real.rpow_sub hpos c 1, Real.rpow_one]
  ring

/-- The exact derivative `f' = U^(-1/4) * (1 - v/2)`. -/
theorem paperF_hasDerivAt (r : ℝ) :
    HasDerivAt paperF
      (paperU r ^ (-(1 : ℝ) / 4) * (1 - paperV r / 2)) r := by
  have hp := hasDerivAt_positive_rpow (paperU_hasDerivAt r)
    (paperU_pos r) (-(1 : ℝ) / 4)
  convert (hasDerivAt_id r).mul hp using 1
  · funext s
    rfl
  · simp only [paperV, id_eq]
    field_simp [(paperU_pos r).ne']
    ring

/-- The exact derivative `a' = -(1/(4L)) * eta * a`. -/
theorem paperA_hasDerivAt (r : ℝ) :
    HasDerivAt paperA
      (-(1 / (4 * paperL r)) * paperEta r * paperA r) r := by
  have hp := hasDerivAt_positive_rpow (paperL_hasDerivAt r)
    (paperL_pos r) (-(1 : ℝ) / 8)
  convert hp using 1
  · rfl
  · simp only [paperA, paperEta]
    field_simp [(paperU_pos r).ne', (paperL_pos r).ne']
    ring

/-- The exact derivative `b' = -(1 + 3/(2L)) * eta * b`. -/
theorem paperB_hasDerivAt (r : ℝ) :
    HasDerivAt paperB
      (-(1 + 3 / (2 * paperL r)) * paperEta r * paperB r) r := by
  have hU := hasDerivAt_positive_rpow (paperU_hasDerivAt r)
    (paperU_pos r) (-(1 : ℝ) / 2)
  have hL := hasDerivAt_positive_rpow (paperL_hasDerivAt r)
    (paperL_pos r) (-(3 : ℝ) / 4)
  convert (hasDerivAt_const r (1 / 2 : ℝ)).mul (hU.mul hL) using 1
  · funext s
    simp only [paperB, Pi.mul_apply]
  · simp only [paperB, paperEta, zero_mul, zero_add]
    field_simp [(paperU_pos r).ne', (paperL_pos r).ne']
    <;> ring

theorem paperA_deriv_ratio (r : ℝ) :
    deriv paperA r / paperA r = -(1 / (4 * paperL r)) * paperEta r := by
  rw [(paperA_hasDerivAt r).deriv]
  exact mul_div_cancel_right₀ _ (paperA_pos r).ne'

theorem paperB_deriv_ratio (r : ℝ) :
    deriv paperB r / paperB r = -(1 + 3 / (2 * paperL r)) * paperEta r := by
  rw [(paperB_hasDerivAt r).deriv]
  exact mul_div_cancel_right₀ _ (paperB_pos r).ne'

/-- The ratio involving `f` is stated only away from its zero. -/
theorem paperF_deriv_ratio {r : ℝ} (hr : r ≠ 0) :
    deriv paperF r / paperF r = 1 / r - paperEta r / 2 := by
  have hpow : paperU r ^ (-(1 : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos (paperU_pos r) _).ne'
  rw [(paperF_hasDerivAt r).deriv]
  apply (div_eq_iff (mul_ne_zero hr hpow)).mpr
  simp only [paperV, paperEta]
  field_simp [hr, (paperU_pos r).ne']

end

end RicciVerification
