module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Analytic.Constructions

/-! Entire divided sine and its evenness. These are scalar regularity
suppliers for the genuine polar metric chart; no geometric convergence
conclusion is assumed here. The divided slope and analytic calculus are
reused from the pinned Mathlib with their original attribution. -/
@[expose] public section

namespace RicciVerification.PoleRegularity
noncomputable section

/-- The entire extension of complex `sin z / z` at the origin. -/
def complexSinc : ℂ → ℂ := dslope Complex.sin 0

@[simp] theorem complexSinc_zero : complexSinc 0 = 1 := by
  simp [complexSinc, Complex.deriv_sin]

 theorem complexSinc_mul (z : ℂ) : z * complexSinc z = Complex.sin z := by
  simpa [complexSinc] using sub_smul_dslope Complex.sin 0 z

 theorem complexSinc_neg (z : ℂ) : complexSinc (-z) = complexSinc z := by
  by_cases hz : z = 0
  · simp [hz]
  apply mul_left_cancel₀ hz
  have hn := complexSinc_mul (-z)
  simp only [neg_mul, Complex.sin_neg] at hn
  exact (neg_injective hn).trans (complexSinc_mul z).symm

 theorem complexSinc_ofReal (r : ℝ) : complexSinc (r : ℂ) = (Real.sinc r : ℂ) := by
  by_cases hr : r = 0
  · simp [hr]
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp [complexSinc, dslope_of_ne _ hc, slope_def_field,
    Real.sinc_of_ne_zero hr, Complex.ofReal_sin]

 theorem analyticAt_complexSinc (z : ℂ) : AnalyticAt ℂ complexSinc z := by
  exact (Complex.analyticAt_sin (x := z)).dslope 0

 theorem analyticOnNhd_complexSinc : AnalyticOnNhd ℂ complexSinc Set.univ :=
  fun z _ => analyticAt_complexSinc z

#print axioms complexSinc_neg
#print axioms complexSinc_ofReal
#print axioms analyticOnNhd_complexSinc

end
end RicciVerification.PoleRegularity
