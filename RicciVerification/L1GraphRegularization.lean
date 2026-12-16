module

public import RicciVerification.L1FiberRegularization

/-! Actual smooth graph-cut regularization with a uniform integral error.
The state measure is the genuine real-line by unit-torus Haar product.
Finite-cylinder integrability and Fubini discharge the infinite-measure
issues; no perimeter formula or dominated convergence conclusion is
assumed. This is preparation for the actual X-direction bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory Set
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def graphRegularization (ψ : Circle × Circle → ℝ) (ε : ℝ) (w : State) : ℝ :=
  smoothedFiber ε (ψ w.2) w.1

def graphSmoothingError (ψ : Circle × Circle → ℝ) (ε : ℝ) (w : State) : ℝ :=
  graphRegularization ψ ε w-graphIndicator ψ w

lemma graphRegularization_measurable (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ) (ε : ℝ) :
    Measurable (graphRegularization ψ ε) := by
  exact Real.smoothTransition.continuous.measurable.comp
    ((measurable_fst.sub (hψ.comp measurable_snd)).div_const ε)

lemma graphSmoothingError_measurable (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ) (ε : ℝ) :
    Measurable (graphSmoothingError ψ ε) :=
  (graphRegularization_measurable ψ hψ ε).sub (graphIndicator_measurable ψ hψ)

lemma graphSmoothingError_norm_le_one (ψ : Circle × Circle → ℝ) (ε : ℝ) (w : State) :
    ‖graphSmoothingError ψ ε w‖ ≤ 1 := by
  rcases w with ⟨b,q⟩
  simpa only [graphSmoothingError,graphRegularization,graphIndicator_mk] using
    smoothedFiber_error_norm_le_one ε (ψ q) b

lemma graphSmoothingError_zero_off (ψ : Circle × Circle → ℝ) {ε : ℝ} (hε : 0 < ε)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) {w : State}
    (hw : w ∉ Icc (-B) (B+ε) ×ˢ (univ : Set (Circle × Circle))) :
    graphSmoothingError ψ ε w = 0 := by
  rcases w with ⟨b,q⟩
  change smoothedFiber ε (ψ q) b-fiberIndicator (ψ q) b = 0
  apply smoothedFiber_error_zero_off hε (ψ q)
  intro hh
  apply hw
  exact ⟨⟨(abs_le.mp (hB q)).1.trans hh.1,
    hh.2.trans (by linarith [(abs_le.mp (hB q)).2])⟩,mem_univ _⟩

/-- Actual global error integrability on the infinite state space. -/
theorem graphSmoothingError_integrable (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) :
    Integrable (graphSmoothingError ψ ε) stateMeasure := by
  classical
  let C : Set State := Icc (-B) (B+ε) ×ˢ (univ : Set (Circle × Circle))
  have hC : MeasurableSet C := measurableSet_Icc.prod MeasurableSet.univ
  have hCf : stateMeasure C ≠ ∞ := by
    unfold stateMeasure C
    rw [Measure.prod_prod]
    finiteness
  have hd : Integrable (C.indicator (fun _ : State => (1 : ℝ))) stateMeasure :=
    (integrableOn_const hCf).integrable_indicator hC
  apply hd.mono' (graphSmoothingError_measurable ψ hψ ε).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  by_cases hw : w ∈ C
  · simpa only [Set.indicator_of_mem hw] using graphSmoothingError_norm_le_one ψ ε w
  · rw [graphSmoothingError_zero_off ψ hε hB hw,norm_zero,Set.indicator_of_notMem hw]

/-- Genuine L1 approximation error at most ε, uniform in every bounded
measurable periodic graph and independent of its height bound. -/
theorem graphSmoothingError_integral (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) :
    (∫ w : State, ‖graphSmoothingError ψ ε w‖ ∂stateMeasure) ≤ ε := by
  have hf := graphSmoothingError_integrable ψ hψ hε hB
  rw [stateMeasure] at hf ⊢
  rw [integral_prod_symm _ hf.norm]
  have hconst : Integrable (fun _ : Circle × Circle => ε)
      ((volume : Measure Circle).prod (volume : Measure Circle)) := integrable_const _
  calc
    _ ≤ ∫ _q : Circle × Circle, ε
        ∂((volume : Measure Circle).prod (volume : Measure Circle)) := by
      apply integral_mono hf.norm.integral_prod_right hconst
      intro q
      simpa only [graphSmoothingError,graphRegularization,graphIndicator_mk] using
        smoothedFiber_error_integral hε (ψ q)
    _ = ε := by
      rw [integral_const]
      simp [Measure.real,← univ_prod_univ,Measure.prod_prod,AddCircle.measure_univ]

#print axioms graphRegularization_measurable
#print axioms graphSmoothingError_integrable
#print axioms graphSmoothingError_integral

end
end RicciVerification.L1Endpoint
