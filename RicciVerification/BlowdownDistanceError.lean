module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit real error bookkeeping for genuine axis truncation. These
lemmas contain no assumed metric or convergence conclusions. -/
@[expose] public section

namespace RicciVerification.Blowdown

 theorem clamp_factor_error {D D' E E' C T δ : ℝ} (hC : 1≤C)
    (hD' : D'≤2*T) (hDerr : |D'-D|≤2*δ) (hEerr : |E'-E|≤2*δ)
    (hED : E'≤C*D') (hDE : D'≤C*E') :
    |E-D|≤4*δ+(C-1)*(2*T) := by
  have hmid : |E'-D'|≤(C-1)*D' := by
    by_cases h : E'≤D'
    · have hsmall : D'-E'≤(C-1)*E' := by nlinarith only [hDE]
      have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hC)
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hsmall,hmul]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith only [hED]
  have he : |E-E'|≤2*δ := by simpa only [abs_sub_comm] using hEerr
  have h1 := abs_sub_le E E' D
  have h2 := abs_sub_le E' D' D
  have hmul := mul_le_mul_of_nonneg_left hD' (sub_nonneg.mpr hC)
  linarith only [h1,h2,hmid,he,hDerr,hmul]

 theorem explicit_comparison_tolerance {ε T : ℝ} (hε : 0<ε) (hT : 0<T) :
    0<ε/16 ∧ 1<1+ε/(8*(T+1)) ∧
      4*(ε/16)+(1+ε/(8*(T+1))-1)*(2*T)<ε := by
  have hden : 0<8*(T+1) := by positivity
  have hfrac : 0<ε/(8*(T+1)) := div_pos hε hden
  have hprod := div_mul_cancel₀ ε hden.ne'
  refine ⟨by positivity,by linarith,?_⟩
  nlinarith only [hprod,hfrac,hε]

#print axioms clamp_factor_error
#print axioms explicit_comparison_tolerance
end RicciVerification.Blowdown
