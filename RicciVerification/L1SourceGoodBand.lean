module

public import RicciVerification.L1SourceEnergy
public import RicciVerification.L1TorusCentralBand
public import RicciVerification.L1TorusJetEnergy

/-! One genuine source graph family with simultaneous absolute energy
and central oscillation estimates. The actual compact bump bounds and
one feasible integer rho are chosen first. No energy, oscillation,
metric or L1 embedding conclusion is an input. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual source graphs at their alpha⁴ stages have one absolute
intrinsic L2 energy bound and genuine unit-torus central oscillation at
every shift in a positive-width band at every preceding insertion scale. The same rho and the same graph serve
both assertions, uniformly over every integer alpha≥2. -/
theorem sourceGraph_absolute_energy_and_central_band : ∃ ρ : ℕ, 2 ≤ ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (α : ℕ) (hα : 0 < α) (hρ : 0 < ρ), 2 ≤ α →
      Integrable (fun q : ℝ × ℝ =>
        (graphIntrinsicDerivative (sourceGraph α ρ hα hρ (α^4)) (sourceGraph α ρ hα hρ (α^4)) q)^2) ∧
      sourceIntrinsicEnergy α ρ hα hρ (α^4) ≤ K ∧
      ∀ (i : ℕ) (t : ℝ), i < α^4 →
        (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ t →
        t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2 →
        (1/1152 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
          torusCentralOscillation (sourceGraph α ρ hα hρ (α^4)) t := by
  obtain ⟨C0,hC0,hfirst,hsecond⟩ := baseBumpFunction_derivative_bounds
  let C := C0+1
  have hC : 1 ≤ C := by dsimp [C];linarith
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hC0C : C0 ≤ C := by dsimp [C];linarith
  have hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C := by
    intro u
    have hh : |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C0 := by
      simpa [baseBumpPartial,bumpDirection] using hfirst 0 u
    exact hh.trans hC0C
  have hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C := by
    intro u
    have hh : |graphVerticalDerivative baseBumpFunction u| ≤ C0 := by
      simpa [graphVerticalDerivative,baseBumpPartial,bumpDirection] using hfirst 1 u
    exact hh.trans hC0C
  have he : baseBumpPartial 1 = graphVerticalDerivative baseBumpFunction := by
    funext w
    simp [baseBumpPartial,bumpDirection,graphVerticalDerivative]
  have hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C := by
    intro u
    have hh : |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C0 := by
      simpa only [baseBumpSecondPartial,he,bumpDirection,show (1 : Fin 2) ≠ 0 by decide,
        ite_false,graphVerticalDerivative] using hsecond 1 1 u
    exact hh.trans hC0C
  have hl : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨ρ,hρ⟩ := exists_nat_gt (max (14*C+8) (max (2+8*C) (14*C/Real.log (4/3 : ℝ))))
  have hlarge : 14*C+8 ≤ (ρ : ℝ) := (le_max_left _ _).trans hρ.le
  have hρR : 2+8*C ≤ (ρ : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hρ.le)
  have hρ2R : (2 : ℝ) ≤ ρ := by linarith
  have hρ2 : 2 ≤ ρ := by exact_mod_cast hρ2R
  have hr : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ2R
  have hsmall : 14*C/(ρ : ℝ) ≤ Real.log (4/3 : ℝ) := by
    apply (div_le_iff₀ hr).2
    have hb := (le_max_right (2+8*C) (14*C/Real.log (4/3 : ℝ))).trans ((le_max_right _ _).trans hρ.le)
    have hh := (div_le_iff₀ hl).1 hb
    nlinarith
  have hs : 14*C/(ρ : ℝ) ≤ Real.log 2 := hsmall.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hpow2 : 1 ≤ (ρ : ℝ)^2 := one_le_pow₀ (by linarith)
  have hpow : (ρ : ℝ) ≤ (ρ : ℝ)^3 := by
    calc
      (ρ : ℝ) = (ρ : ℝ)*1 := by ring
      _ ≤ (ρ : ℝ)*(ρ : ℝ)^2 := mul_le_mul_of_nonneg_left hpow2 hr.le
      _ = (ρ : ℝ)^3 := by ring
  have hρ3 : 2+8*C ≤ (ρ : ℝ)^3 := hρR.trans hpow
  have hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C := fun u => (hsecond 0 1 u).trans hC0C
  have hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C := fun u => (hsecond 0 0 u).trans hC0C
  have hcoef : 0 ≤ sourceEnergyCoefficient C := by unfold sourceEnergyCoefficient sourcePairingCoefficient;positivity
  refine ⟨ρ,hρ2,sourceEnergyCoefficient C+1,by linarith,?_⟩
  intro α hα hρ hα2
  refine ⟨sourceGraph_intrinsicDerivative_sq_integrable C hCpos.le hβx hβz α ρ hα hρ hρ2 hs (α^4),
    (sourceIntrinsicEnergy_uniform C hCpos.le hβx hβz hβzz hβxz hβxx
      α ρ hα hρ hρ2 hs hρ3 le_rfl).trans (by linarith),?_⟩
  intro i t hi htlo hthi
  exact sourceTorusOscillation_band_lower C hCpos.le hβx hβz α ρ hα hα2 hρ hρ2 hs hsmall hlarge
    (show i+1 ≤ α^4 by omega) htlo hthi


/-- The same actual source graphs have one absolute intrinsic L1 bound
and a genuine central lower bound on each whole positive-width band. -/
theorem sourceGraph_absolute_gradient_and_central_band : ∃ ρ : ℕ, 2 ≤ ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (α : ℕ) (hα : 0 < α) (hρ : 0 < ρ), 2 ≤ α →
      (∫ q : PeriodCircle × PeriodCircle, |torusIntrinsicDerivative (sourceGraph α ρ hα hρ (α^4)) q|
        ∂((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle))) ≤ K ∧
      ∀ (i : ℕ) (t : ℝ), i < α^4 →
        (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ t →
        t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2 →
        (1/1152 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
          torusCentralOscillation (sourceGraph α ρ hα hρ (α^4)) t := by
  obtain ⟨ρ,hρ2,K,hK,hall⟩ := sourceGraph_absolute_energy_and_central_band
  refine ⟨ρ,hρ2,K+1,by linarith,?_⟩
  intro α hα hρ hα2
  obtain ⟨_,henergy,hcentral⟩ := hall α hα hρ hα2
  refine ⟨(torusIntrinsicDerivative_l1_le_energy _).trans ?_,hcentral⟩
  exact add_le_add henergy le_rfl

#print axioms sourceGraph_absolute_energy_and_central_band
#print axioms sourceGraph_absolute_gradient_and_central_band

end
end RicciVerification.L1Endpoint
