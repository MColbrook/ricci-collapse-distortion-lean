module

public import RicciVerification.L1TorusJets
public import RicciVerification.L1TorusIntegration
public import RicciVerification.L1SourceGoodGraphs

/-! True torus intrinsic energy and its actual L1 bound. The actual
quotient derivative is integrated over the true fundamental square,
where proved jet matching identifies its energy with the compact source
energy. Elementary Young bounds suffice for an absolute L1 constant. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

lemma continuousTorus_integrable (f : PeriodCircle × PeriodCircle → ℝ) (hf : Continuous f) :
    Integrable f ((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle)) := by
  have hc : HasCompactSupport f := isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  exact hf.integrable_of_hasCompactSupport hc

/-- Actual squared quotient-derivative integral equals the actual
source intrinsic energy, including true integrability on both sides. -/
theorem torusIntrinsicDerivative_sq_integral (ψ : CompactGraph) :
    (∫ q : PeriodCircle × PeriodCircle, (torusIntrinsicDerivative ψ q)^2
      ∂((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle))) =
        ∫ q : ℝ × ℝ, (graphIntrinsicDerivative ψ ψ q)^2 := by
  have hfsq : Continuous (fun q : PeriodCircle × PeriodCircle => (torusIntrinsicDerivative ψ q)^2) :=
    (torusIntrinsicDerivative_continuous ψ).pow 2
  rw [torus_integral_unit_square _ hfsq]
  calc
    _ = ∫ q : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) q)^2 := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      intro q _
      change (torusIntrinsicDerivative ψ ((q.1 : PeriodCircle),(q.2 : PeriodCircle)))^2 = _
      rw [torusIntrinsicDerivative_coe]
    _ = _ := graphPeriodize_intrinsic_energy_eq ψ

/-- Genuine L1 intrinsic derivative bound from genuine source energy;
no sharp numerical constant is required for the endpoint construction. -/
theorem torusIntrinsicDerivative_l1_le_energy (ψ : CompactGraph) :
    (∫ q : PeriodCircle × PeriodCircle, |torusIntrinsicDerivative ψ q|
      ∂((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle))) ≤
        (∫ q : ℝ × ℝ, (graphIntrinsicDerivative ψ ψ q)^2)+1 := by
  let μ := (volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle)
  have hI := torusIntrinsicDerivative_continuous ψ
  have hi : Integrable (fun q => |torusIntrinsicDerivative ψ q|) μ := continuousTorus_integrable _ hI.abs
  have hs : Integrable (fun q => (torusIntrinsicDerivative ψ q)^2) μ := continuousTorus_integrable _ (hI.pow 2)
  have hc : Integrable (fun _ : PeriodCircle × PeriodCircle => (1 : ℝ)) μ := integrable_const _
  have hu : μ (univ : Set (PeriodCircle × PeriodCircle)) = 1 := by
    dsimp [μ]
    rw [←univ_prod_univ,Measure.prod_prod]
    simp [AddCircle.measure_univ]
  calc
    _ ≤ ∫ q : PeriodCircle × PeriodCircle, ((torusIntrinsicDerivative ψ q)^2+1) ∂μ := by
      apply integral_mono hi (hs.add hc)
      intro q
      change |torusIntrinsicDerivative ψ q| ≤ (torusIntrinsicDerivative ψ q)^2+1
      nlinarith [sq_nonneg (|torusIntrinsicDerivative ψ q|-(1/2 : ℝ)),sq_abs (torusIntrinsicDerivative ψ q)]
    _ = (∫ q : PeriodCircle × PeriodCircle, (torusIntrinsicDerivative ψ q)^2 ∂μ)+1 := by
      rw [integral_add (f := fun q => (torusIntrinsicDerivative ψ q)^2) (g := fun _ => (1 : ℝ)) hs hc,integral_const]
      simp only [Measure.real,hu,ENNReal.toReal_one,smul_eq_mul,one_mul]
    _ = _ := by rw [torusIntrinsicDerivative_sq_integral]

/-- The same actual graph family has one absolute torus intrinsic L1
bound and actual central oscillations at every preceding insertion scale. -/
theorem sourceGraph_absolute_torus_gradient_and_central : ∃ ρ : ℕ, 2 ≤ ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (α : ℕ) (hα : 0 < α) (hρ : 0 < ρ), 2 ≤ α →
      (∫ q : PeriodCircle × PeriodCircle, |torusIntrinsicDerivative (sourceGraph α ρ hα hρ (α^4)) q|
        ∂((volume : Measure PeriodCircle).prod (volume : Measure PeriodCircle))) ≤ K ∧
      ∀ i : ℕ, i < α^4 →
        (1/1152 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
          torusCentralOscillation (sourceGraph α ρ hα hρ (α^4))
            ((1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) := by
  obtain ⟨ρ,hρ2,K,hK,hall⟩ := sourceGraph_absolute_energy_and_central
  refine ⟨ρ,hρ2,K+1,by linarith,?_⟩
  intro α hα hρ hα2
  obtain ⟨_,henergy,hcentral⟩ := hall α hα hρ hα2
  refine ⟨(torusIntrinsicDerivative_l1_le_energy _).trans ?_,hcentral⟩
  exact add_le_add henergy le_rfl

#print axioms continuousTorus_integrable
#print axioms torusIntrinsicDerivative_sq_integral
#print axioms torusIntrinsicDerivative_l1_le_energy
#print axioms sourceGraph_absolute_torus_gradient_and_central

end
end RicciVerification.L1Endpoint
