module

public import RicciVerification.L1GraphRegularization

/-! Actual L1 maps from smoothed graph cuts and their uniform error.
The individual epigraph functions are not asserted integrable: all L1
classes here consist of proved integrable differences. Measure invariance
and the actual global smoothing error give the explicit bound2ε. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

variable (ψ : Circle × Circle → ℝ)

def smoothedGraphDifference (ε : ℝ) (g : HeisenbergPoint 1) (w : State) : ℝ :=
  graphRegularization ψ ε (action g w)-graphRegularization ψ ε w

lemma smoothedGraphDifference_decomposition (ε : ℝ) (g : HeisenbergPoint 1) (w : State) :
    smoothedGraphDifference ψ ε g w = graphDifference ψ g w+
      graphSmoothingError ψ ε (action g w)-graphSmoothingError ψ ε w := by
  unfold smoothedGraphDifference graphSmoothingError graphDifference
  ring

lemma smoothedGraphDifference_integrable (hψ : Measurable ψ) {B ε : ℝ}
    (hB : ∀ q, |ψ q| ≤ B) (hε : 0 < ε) (g : HeisenbergPoint 1) :
    Integrable (smoothedGraphDifference ψ ε g) stateMeasure := by
  have he := graphSmoothingError_integrable ψ hψ hε hB
  have hc : Integrable (fun w => graphSmoothingError ψ ε (action g w)) stateMeasure :=
    (action_measurePreserving g).integrable_comp_of_integrable he
  have hg := graphDifference_integrable ψ hψ hB g
  convert (hg.add hc).sub he using 1
  funext w
  exact smoothedGraphDifference_decomposition ψ ε g w

/-- Genuine L1 class of the displayed smoothed graph difference. -/
def smoothedGraphMap (hψ : Measurable ψ) {B ε : ℝ} (hB : ∀ q, |ψ q| ≤ B)
    (hε : 0 < ε) (g : HeisenbergPoint 1) : State →₁[stateMeasure] ℝ :=
  (smoothedGraphDifference_integrable ψ hψ hB hε g).toL1
    (smoothedGraphDifference ψ ε g)

lemma smoothedGraphMap_ae (hψ : Measurable ψ) {B ε : ℝ} (hB : ∀ q, |ψ q| ≤ B)
    (hε : 0 < ε) (g : HeisenbergPoint 1) :
    smoothedGraphMap ψ hψ hB hε g =ᵐ[stateMeasure] smoothedGraphDifference ψ ε g :=
  (smoothedGraphDifference_integrable ψ hψ hB hε g).coeFn_toL1

/-- Actual L1 approximation, uniform in every group element and bounded
measurable periodic graph, with no derivative or perimeter hypothesis. -/
theorem smoothedGraphMap_error (hψ : Measurable ψ) {B ε : ℝ} (hB : ∀ q, |ψ q| ≤ B)
    (hε : 0 < ε) (g : HeisenbergPoint 1) :
    ‖smoothedGraphMap ψ hψ hB hε g-graphMap ψ hψ hB g‖ ≤ 2*ε := by
  have he := graphSmoothingError_integrable ψ hψ hε hB
  have hc : Integrable (fun w => graphSmoothingError ψ ε (action g w)) stateMeasure :=
    (action_measurePreserving g).integrable_comp_of_integrable he
  have hg := graphDifference_integrable ψ hψ hB g
  have hs := smoothedGraphDifference_integrable ψ hψ hB hε g
  have hn : ‖smoothedGraphMap ψ hψ hB hε g-graphMap ψ hψ hB g‖ =
      ∫ w, ‖smoothedGraphDifference ψ ε g w-graphDifference ψ g w‖ ∂stateMeasure := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (smoothedGraphMap ψ hψ hB hε g) (graphMap ψ hψ hB g),
      smoothedGraphMap_ae ψ hψ hB hε g,graphMap_ae ψ hψ hB g] with w hw hs hg
    simpa only [Pi.sub_apply,hs,hg] using congrArg norm hw
  rw [hn]
  calc
    _ ≤ ∫ w, (‖graphSmoothingError ψ ε (action g w)‖+
        ‖graphSmoothingError ψ ε w‖) ∂stateMeasure := by
      apply integral_mono (hs.sub hg).norm (hc.norm.add he.norm)
      intro w
      change ‖smoothedGraphDifference ψ ε g w-graphDifference ψ g w‖ ≤
        ‖graphSmoothingError ψ ε (action g w)‖+‖graphSmoothingError ψ ε w‖
      rw [smoothedGraphDifference_decomposition]
      have hh : graphDifference ψ g w+graphSmoothingError ψ ε (action g w)-
          graphSmoothingError ψ ε w-graphDifference ψ g w =
          graphSmoothingError ψ ε (action g w)-graphSmoothingError ψ ε w := by ring
      rw [hh]
      exact norm_sub_le _ _
    _ = 2*(∫ w, ‖graphSmoothingError ψ ε w‖ ∂stateMeasure) := by
      rw [integral_add hc.norm he.norm]
      have hmp : MeasurePreserving (actionMeasurableEquiv g) stateMeasure stateMeasure :=
        action_measurePreserving g
      have hfun (w : State) : actionMeasurableEquiv g w = action g w := rfl
      have hi := hmp.integral_comp' (fun w : State => ‖graphSmoothingError ψ ε w‖)
      simp only [hfun] at hi
      rw [hi]
      ring
    _ ≤ 2*ε := mul_le_mul_of_nonneg_left (graphSmoothingError_integral ψ hψ hε hB) (by norm_num)

#print axioms smoothedGraphDifference_integrable
#print axioms smoothedGraphMap
#print axioms smoothedGraphMap_error

end
end RicciVerification.L1Endpoint
