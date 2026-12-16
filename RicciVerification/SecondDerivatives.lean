module

public import RicciVerification.Warps
public import RicciVerification.RicciBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual second derivatives of the paper's warping functions

The quotients in this file use `deriv (deriv paperF)`, and similarly for
the other two actual scalar functions. No second-derivative expression
is assumed. The identities correspond to equations (2.3) and the
spherical calculation in the proof of Lemma 2.1 of the source paper.

This is scalar real analysis. Identifying these expressions with the
Ricci tensor of a constructed smooth metric remains a separate task.
All calculus infrastructure and proof-producing tactics come from the
project's pinned Mathlib dependency (Apache-2.0).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace RicciVerification

noncomputable section

/-- Derivative of the actual bounded auxiliary variable. -/
theorem paperV_hasDerivAt (r : ℝ) :
    HasDerivAt paperV (2 * paperEta r / paperU r) r := by
  convert ((hasDerivAt_id r).pow 2).div (paperU_hasDerivAt r)
    (paperU_pos r).ne' using 1
  · funext s
    rfl
  · simp only [paperU, paperEta, Pi.pow_apply, id_eq]
    field_simp [(paperU_pos r).ne']
    ring

/-- The exact identity `eta'=(1-2v)/U`, including at the origin. -/
theorem paperEta_hasDerivAt (r : ℝ) :
    HasDerivAt paperEta ((1 - 2 * paperV r) / paperU r) r := by
  convert (hasDerivAt_id r).div (paperU_hasDerivAt r)
    (paperU_pos r).ne' using 1
  · funext s
    rfl
  · simp only [paperV, id_eq]
    field_simp [(paperU_pos r).ne']

theorem paperEta_scaled_derivative (r : ℝ) :
    paperU r * deriv paperEta r = 1 - 2 * paperV r := by
  rw [(paperEta_hasDerivAt r).deriv]
  field_simp [(paperU_pos r).ne']

theorem paperEta_scaled_square (r : ℝ) :
    paperU r * (paperEta r) ^ 2 = paperV r := by
  simp only [paperEta, paperV]
  field_simp [(paperU_pos r).ne']

/-- Differentiation of `q(r)=1/(4L(r))` gives `q'=-d_q eta`. -/
theorem paperQ_hasDerivAt (r : ℝ) :
    HasDerivAt (fun s => qCoeff (paperL s))
      (-dqCoeff (paperL r) * paperEta r) r := by
  have hden := (hasDerivAt_const r (4 : ℝ)).mul (paperL_hasDerivAt r)
  convert (hasDerivAt_const r (1 : ℝ)).div hden
    (mul_ne_zero (by norm_num) (paperL_pos r).ne') using 1
  · funext s
    rfl
  · simp only [dqCoeff, qCoeff, paperEta, Pi.mul_apply, zero_mul, zero_sub, zero_add]
    field_simp [(paperU_pos r).ne', (paperL_pos r).ne']

/-- Differentiation of `h(r)=1+3/(2L(r))` gives `h'=-d_h eta`. -/
theorem paperH_hasDerivAt (r : ℝ) :
    HasDerivAt (fun s => hCoeff (paperL s))
      (-dhCoeff (paperL r) * paperEta r) r := by
  have hden := (hasDerivAt_const r (2 : ℝ)).mul (paperL_hasDerivAt r)
  have hfrac := (hasDerivAt_const r (3 : ℝ)).div hden
    (mul_ne_zero (by norm_num) (paperL_pos r).ne')
  convert (hasDerivAt_const r (1 : ℝ)).add hfrac using 1
  · funext s
    rfl
  · simp only [dhCoeff, hCoeff, paperEta, Pi.mul_apply, zero_mul, zero_sub, zero_add]
    field_simp [(paperU_pos r).ne', (paperL_pos r).ne']
    ring

/-- Differentiate an established logarithmic-derivative formula.
The hypotheses are genuine first-derivative facts, not second-derivative
or curvature assumptions. -/
theorem secondDeriv_from_logDerivative {w Q : ℝ → ℝ} {r d : ℝ}
    (hw : ∀ s, HasDerivAt w (-Q s * paperEta s * w s) s)
    (hQ : HasDerivAt Q (-d * paperEta r) r) :
    HasDerivAt (deriv w)
      (((-Q r + (2 * Q r + (Q r) ^ 2 + d) * paperV r) / paperU r) * w r) r := by
  have hderiv : deriv w = fun s => -Q s * paperEta s * w s := by
    funext s
    exact (hw s).deriv
  rw [hderiv]
  convert (hQ.neg.mul (paperEta_hasDerivAt r)).mul (hw r) using 1
  simp only [paperEta, paperV, Pi.mul_apply, Pi.neg_apply]
  field_simp [(paperU_pos r).ne']
  ring

/-- Second derivative of the actual horizontal weight, valid at every radius. -/
theorem paperA_deriv_hasDerivAt (r : ℝ) :
    HasDerivAt (deriv paperA)
      (((-qCoeff (paperL r) +
        (2 * qCoeff (paperL r) + (qCoeff (paperL r)) ^ 2 + dqCoeff (paperL r)) *
          paperV r) / paperU r) * paperA r) r := by
  apply secondDeriv_from_logDerivative (w := paperA)
    (Q := fun s => qCoeff (paperL s)) (d := dqCoeff (paperL r))
  · intro s
    simpa only [qCoeff] using paperA_hasDerivAt s
  · exact paperQ_hasDerivAt r

/-- Second derivative of the actual central weight, valid at every radius. -/
theorem paperB_deriv_hasDerivAt (r : ℝ) :
    HasDerivAt (deriv paperB)
      (((-hCoeff (paperL r) +
        (2 * hCoeff (paperL r) + (hCoeff (paperL r)) ^ 2 + dhCoeff (paperL r)) *
          paperV r) / paperU r) * paperB r) r := by
  apply secondDeriv_from_logDerivative (w := paperB)
    (Q := fun s => hCoeff (paperL s)) (d := dhCoeff (paperL r))
  · intro s
    simpa only [hCoeff] using paperB_hasDerivAt s
  · exact paperH_hasDerivAt r

/-- The actual quotient `U a''/a`, with the exact source coefficients. -/
theorem paperA_secondDeriv_ratio (r : ℝ) :
    paperU r * (deriv (deriv paperA) r / paperA r) =
      -qCoeff (paperL r) +
        (2 * qCoeff (paperL r) + (qCoeff (paperL r)) ^ 2 + dqCoeff (paperL r)) *
          paperV r := by
  rw [(paperA_deriv_hasDerivAt r).deriv]
  field_simp [(paperU_pos r).ne', (paperA_pos r).ne']

/-- The actual quotient `U b''/b`, with the exact source coefficients. -/
theorem paperB_secondDeriv_ratio (r : ℝ) :
    paperU r * (deriv (deriv paperB) r / paperB r) =
      -hCoeff (paperL r) +
        (2 * hCoeff (paperL r) + (hCoeff (paperL r)) ^ 2 + dhCoeff (paperL r)) *
          paperV r := by
  rw [(paperB_deriv_hasDerivAt r).deriv]
  field_simp [(paperU_pos r).ne', (paperB_pos r).ne']

/-- Differentiate the globally valid formula for `f'`, without dividing by `r`. -/
theorem paperF_deriv_hasDerivAt (r : ℝ) :
    HasDerivAt (deriv paperF)
      (-(paperF r / paperU r) * (3 / 2 - 5 * paperV r / 4)) r := by
  have hderiv : deriv paperF = fun s =>
      paperU s ^ (-(1 : ℝ) / 4) * (1 - paperV s / 2) := by
    funext s
    exact (paperF_hasDerivAt s).deriv
  rw [hderiv]
  have hpower := hasDerivAt_positive_rpow (paperU_hasDerivAt r)
    (paperU_pos r) (-(1 : ℝ) / 4)
  have hfactor := (hasDerivAt_const r (1 : ℝ)).sub
    ((paperV_hasDerivAt r).div_const 2)
  convert hpower.mul hfactor using 1
  simp only [paperF, paperV, paperEta, Pi.sub_apply]
  field_simp [(paperU_pos r).ne']
  simp only [paperU]
  ring

/-- The spherical second-derivative ratio is stated away from the zero of `f`. -/
theorem paperF_secondDeriv_ratio {r : ℝ} (hr : r ≠ 0) :
    paperU r * (-(deriv (deriv paperF) r) / paperF r) =
      3 / 2 - 5 * paperV r / 4 := by
  have hf : paperF r ≠ 0 :=
    mul_ne_zero hr (Real.rpow_pos_of_pos (paperU_pos r) _).ne'
  rw [(paperF_deriv_hasDerivAt r).deriv]
  field_simp [(paperU_pos r).ne', hf]

/-- The proposed radial curvature expression equals the actual combination
of second derivatives. This identifies scalar expressions only: it does
not assert a Ricci tensor formula for a Riemannian metric. -/
theorem paper_actual_radial_identity {r : ℝ} (hr : r ≠ 0) (m p : ℝ) :
    paperU r *
      (-p * (deriv (deriv paperF) r / paperF r) -
        2 * m * (deriv (deriv paperA) r / paperA r) -
          deriv (deriv paperB) r / paperB r) =
      radialExpr m p (paperL r) (paperV r) := by
  calc
    _ = p * (paperU r * (-(deriv (deriv paperF) r) / paperF r)) -
        2 * m * (paperU r * (deriv (deriv paperA) r / paperA r)) -
          paperU r * (deriv (deriv paperB) r / paperB r) := by ring
    _ = radialExpr m p (paperL r) (paperV r) := by
      rw [paperF_secondDeriv_ratio hr, paperA_secondDeriv_ratio r,
        paperB_secondDeriv_ratio r]
      simp only [radialExpr]
      ring

/-- The exact positive margin for the actual radial second-derivative
combination, obtained after deriving all three second derivatives. -/
theorem paper_actual_radial_margin {r m p : ℝ} (hr : r ≠ 0)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    777 / 4000 ≤ paperU r *
      (-p * (deriv (deriv paperF) r / paperF r) -
        2 * m * (deriv (deriv paperA) r / paperA r) -
          deriv (deriv paperB) r / paperB r) := by
  rw [paper_actual_radial_identity hr]
  exact radialExpr_positive_margin hm0 hm2 hp (paperL_ge_hundred r)
    (paperV_nonneg r) (paperV_lt_one r).le

theorem paper_actual_radial_positive {r m p : ℝ} (hr : r ≠ 0)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    0 < -p * (deriv (deriv paperF) r / paperF r) -
      2 * m * (deriv (deriv paperA) r / paperA r) -
        deriv (deriv paperB) r / paperB r := by
  have hmargin := paper_actual_radial_margin hr hm0 hm2 hp
  have hpositive : 0 < paperU r *
      (-p * (deriv (deriv paperF) r / paperF r) -
        2 * m * (deriv (deriv paperA) r / paperA r) -
          deriv (deriv paperB) r / paperB r) := by linarith
  exact pos_of_mul_pos_right hpositive (paperU_pos r).le

end

#print axioms paperEta_hasDerivAt
#print axioms paperQ_hasDerivAt
#print axioms paperH_hasDerivAt
#print axioms secondDeriv_from_logDerivative
#print axioms paperA_secondDeriv_ratio
#print axioms paperB_secondDeriv_ratio
#print axioms paperF_secondDeriv_ratio
#print axioms paper_actual_radial_identity
#print axioms paper_actual_radial_margin
#print axioms paper_actual_radial_positive

end RicciVerification
