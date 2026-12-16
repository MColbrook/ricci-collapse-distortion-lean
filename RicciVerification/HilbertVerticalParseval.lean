module

public import RicciVerification.HilbertVerticalFiber
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Finite central Fourier Parseval

Only finite trigonometric polynomials occur here. Orthogonality of Mathlib's
actual circle characters gives the identity; no spectral decomposition or
Poincare conclusion is assumed. The Fourier and L2 infrastructure is reused
from Mathlib's `Analysis/Fourier/AddCircle.lean`, under Apache-2.0.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory

namespace RicciVerification.HilbertVertical

noncomputable section

def trigPolynomial (T : ℝ) (a : ℤ →₀ ℂ) : C(AddCircle T, ℂ) :=
  a.sum fun z c => c • AddCircle.fourier (T := T) z

def trigPolynomialL2 (T : ℝ) [Fact (0 < T)] (a : ℤ →₀ ℂ) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
  a.sum fun z c => c • AddCircle.fourierLp (T := T) 2 z

theorem toLp_trigPolynomial (T : ℝ) [Fact (0 < T)] (a : ℤ →₀ ℂ) :
    ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℂ (trigPolynomial T a) =
      trigPolynomialL2 T a := by
  classical
  simp only [trigPolynomial, trigPolynomialL2, Finsupp.sum, map_sum, map_smul, AddCircle.fourierLp]

theorem trigPolynomialL2_norm_sq (T : ℝ) [Fact (0 < T)] (a : ℤ →₀ ℂ) :
    ‖trigPolynomialL2 T a‖^2 = a.sum (fun _ c => ‖c‖^2) := by
  classical
  have hv := AddCircle.orthonormal_fourier (T := T)
  have hi := hv.inner_finsupp_eq_sum_left a a
  simp only [Finsupp.linearCombination_apply] at hi
  have hscalar (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
    rw [Complex.conj_mul']
    norm_cast
  calc
    _ = (inner ℂ (trigPolynomialL2 T a) (trigPolynomialL2 T a)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (a.sum (fun z c => conj c * a z)).re := by
      apply congrArg Complex.re
      exact hi
    _ = _ := by
      simp only [Finsupp.sum]
      change Complex.reCLM (∑ x ∈ a.support, conj (a x) * a x) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro z _
      exact hscalar (a z)

theorem continuousMap_toLp_norm_sq {T : ℝ} [Fact (0 < T)] (P : C(AddCircle T, ℂ)) :
    ‖ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℂ P‖^2 =
      ∫ x, ‖P x‖^2 ∂AddCircle.haarAddCircle := by
  have hi := ContinuousMap.inner_toLp (μ := AddCircle.haarAddCircle (T := T)) P P
  have hcont : Continuous (fun x : AddCircle T => P x * conj (P x)) := by fun_prop
  have hint : Integrable (fun x : AddCircle T => P x * conj (P x)) AddCircle.haarAddCircle :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi, ← integral_re hint]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Complex.mul_conj']
  norm_cast

/-- Finite Parseval for actual circle characters and an arbitrary finite
integer-frequency coefficient function. -/
theorem finite_parseval (T : ℝ) [Fact (0 < T)] (a : ℤ →₀ ℂ) :
    (∫ x, ‖trigPolynomial T a x‖^2 ∂AddCircle.haarAddCircle) =
      a.sum (fun _ c => ‖c‖^2) := by
  rw [← continuousMap_toLp_norm_sq, toLp_trigPolynomial, trigPolynomialL2_norm_sq]

#print axioms finite_parseval

end
end RicciVerification.HilbertVertical
