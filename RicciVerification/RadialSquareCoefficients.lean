module

public import RicciVerification.RadialSinc
public import TauCeti.Analysis.Complex.EvenAnalytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Entire square-variable coefficients for pole charts.

The existence of a factor of an even entire function is reused from
TauCeti `AnalyticOnNhd.exists_comp_sq_eq_of_even`, pinned commit
c7c4564a2d2b8569c6b0b754ab2de02515355909, by The Tau Ceti contributors
(Apache-2.0). Divided slopes and scalar restriction are Mathlib results.
This file establishes genuine analytic scalar extensions; it assumes no
metric convergence or geometric conclusion. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.PoleRegularity
noncomputable section

 theorem exists_squareSinc :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Set.univ ∧
      ∀ z, g (z^2) = complexSinc z := by
  have hf : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => complexSinc q.2) Set.univ := by
    intro q _
    exact (analyticAt_complexSinc q.2).comp analyticAt_snd
  obtain ⟨g, hg, heq⟩ := hf.exists_comp_sq_eq_of_even
    (fun p t => complexSinc_neg t)
  refine ⟨fun z => g (0,z), ?_, fun z => heq 0 z⟩
  intro z _
  exact (hg (0,z) (Set.mem_univ _)).comp (analyticAt_const.prod analyticAt_id)

/-- An entire factor with `squareSincComplex (z²) = sin(z)/z`, including zero. -/
def squareSincComplex : ℂ → ℂ := Classical.choose exists_squareSinc

 theorem analyticOnNhd_squareSincComplex :
    AnalyticOnNhd ℂ squareSincComplex Set.univ :=
  (Classical.choose_spec exists_squareSinc).1

 theorem squareSincComplex_sq (z : ℂ) :
    squareSincComplex (z^2) = complexSinc z :=
  (Classical.choose_spec exists_squareSinc).2 z

/-- The real analytic extension of `sinc(sqrt(s))` to every real `s`.
The defining entire factor removes the square-root singularity at zero. -/
def sigma (s : ℝ) : ℝ := (squareSincComplex (s : ℂ)).re

 theorem analyticAt_sigma (s : ℝ) : AnalyticAt ℝ sigma s := by
  have hf : AnalyticAt ℝ squareSincComplex (s : ℂ) :=
    (analyticOnNhd_squareSincComplex _ (Set.mem_univ _)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hf.comp (Complex.ofRealCLM.analyticAt s))

 theorem analyticOnNhd_sigma : AnalyticOnNhd ℝ sigma Set.univ :=
  fun s _ => analyticAt_sigma s

 theorem contDiff_sigma {n : WithTop ℕ∞} : ContDiff ℝ n sigma :=
  analyticOnNhd_sigma.contDiff

 theorem sigma_sq (r : ℝ) : sigma (r^2) = Real.sinc r := by
  unfold sigma
  rw [Complex.ofReal_pow, squareSincComplex_sq, complexSinc_ofReal]
  rfl

@[simp] theorem sigma_zero : sigma 0 = 1 := by
  simpa using sigma_sq 0

/-- The analytic quotient `(1-sigma(s)^2)/s`, extended at `s=0`. -/
def rho : ℝ → ℝ := dslope (fun s : ℝ => 1-sigma s^2) 0

 theorem analyticAt_rho (s : ℝ) : AnalyticAt ℝ rho s := by
  exact (analyticAt_const.sub ((analyticAt_sigma s).pow 2)).dslope 0

 theorem contDiff_rho {n : WithTop ℕ∞} : ContDiff ℝ n rho :=
  AnalyticOnNhd.contDiff (fun s _ => analyticAt_rho s)

 theorem mul_rho (s : ℝ) : s * rho s = 1-sigma s^2 := by
  have h := sub_smul_dslope (𝕜 := ℝ) (E := ℝ) (fun t : ℝ => 1-sigma t^2) 0 s
  change (s-0) * rho s = (1-sigma s^2) - (1-sigma 0^2) at h
  rw [sub_zero, sigma_zero] at h
  norm_num at h
  exact h

#print axioms exists_squareSinc
#print axioms contDiff_sigma
#print axioms sigma_sq
#print axioms contDiff_rho
#print axioms mul_rho

end
end RicciVerification.PoleRegularity
