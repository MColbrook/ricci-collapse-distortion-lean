module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact quadratic stability of the split pointed metric energy.
All numerical margins are ordinary proof-producing ordered-field
inequalities checked by Lean. The hypotheses here are purely algebraic;
actual chart coefficient and contact-form estimates are supplied separately.
No geometric comparison, convergence or path-distance result is assumed. -/
@[expose] public section
set_option maxHeartbeats 600000
namespace RicciVerification.Geometry

/-- Weighted Young inequality from an actual squared error estimate,
including the zero-error parameter. -/
theorem quadratic_cross_error {H δ z e : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (he : e^2 ≤ δ^2*H) : |2*z*e| ≤ δ*(z^2+H) := by
  by_cases hd : δ=0
  · subst δ
    have hz : e=0 := by nlinarith [sq_nonneg e]
    simp only [hz,mul_zero,abs_zero,zero_mul,le_refl]
  · have hd0 : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hd)
    have hp : 2*z*e ≤ δ*(z^2+H) := by
      apply (mul_le_mul_iff_left₀ hd0).mp
      nlinarith [sq_nonneg (δ*z-e)]
    have hm : -(δ*(z^2+H)) ≤ 2*z*e := by
      apply (mul_le_mul_iff_left₀ hd0).mp
      nlinarith [sq_nonneg (δ*z+e)]
    exact abs_le.mpr ⟨hm,hp⟩

/-- Split radial/horizontal/contact energies remain uniformly comparable
under simultaneous relative coefficient and weighted one-form errors. -/
theorem split_quadratic_perturbation {P H P' H' z e c δ : ℝ}
    (hP : 0 ≤ P) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hPlo : (1-δ)*P ≤ P') (hPhi : P' ≤ (1+δ)*P)
    (hHlo : (1-δ)*H ≤ H') (hHhi : H' ≤ (1+δ)*H)
    (he : e^2 ≤ δ^2*H) (hc1 : 1 ≤ c) (hchi : c ≤ 1+δ) :
    (1-20*δ)*(P+H+z^2) ≤ P'+H'+c^2*(z+e)^2 ∧
      P'+H'+c^2*(z+e)^2 ≤ (1+20*δ)*(P+H+z^2) := by
  obtain ⟨hcrossLo,hcrossHi⟩ := abs_le.mp (quadratic_cross_error (z := z) hH hδ he)
  have hd2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have hdH := mul_le_mul_of_nonneg_right hd2 hH
  have hdZ := mul_le_mul_of_nonneg_right hd2 (sq_nonneg z)
  have hdP0 := mul_nonneg hδ hP
  have hdH0 := mul_nonneg hδ hH
  have hdZ0 := mul_nonneg hδ (sq_nonneg z)
  have hc2 : c^2 ≤ 1+3*δ := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ c) hchi 2
    nlinarith
  have hc2lo : 1 ≤ c^2 := by nlinarith [sq_nonneg (c-1)]
  have hzeLo : (1-δ)*z^2-δ*H ≤ (z+e)^2 := by nlinarith [sq_nonneg e]
  have hzeHi : (z+e)^2 ≤ (1+δ)*z^2+2*δ*H := by nlinarith
  have hclo : (z+e)^2 ≤ c^2*(z+e)^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc2lo (sq_nonneg (z+e))
  have hchi' : c^2*(z+e)^2 ≤ (1+3*δ)*((1+δ)*z^2+2*δ*H) :=
    (mul_le_mul_of_nonneg_right hc2 (sq_nonneg (z+e))).trans
      (mul_le_mul_of_nonneg_left hzeHi (by nlinarith : 0 ≤ 1+3*δ))
  constructor <;> nlinarith

#print axioms quadratic_cross_error
#print axioms split_quadratic_perturbation

end RicciVerification.Geometry
