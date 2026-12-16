module

public import RicciVerification.L1ShearFlow
public import RicciVerification.L1CurveIntegral
public import RicciVerification.L1SmoothedCut
import Mathlib.Tactic.Abel

/-! Genuine X-direction norm bound for the actual periodic graph cut.
The actual smoothed cut is integrated along the actual source X action,
using the proved actual product integrability and measure invariance.
The proved2epsilon approximation then removes smoothing without any
assumed perimeter or cut-distance theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def torusIntrinsicMass (ψ : CompactGraph) : ℝ :=
  ∫ q : Circle × Circle, |torusIntrinsicDerivative ψ q| ∂((volume : Measure Circle).prod (volume : Measure Circle))
def torusVerticalMass (ψ : CompactGraph) : ℝ :=
  ∫ q : Circle × Circle, |torusVerticalDerivative ψ q| ∂((volume : Measure Circle).prod (volume : Measure Circle))

lemma torusVerticalMass_nonneg (ψ : CompactGraph) : 0 ≤ torusVerticalMass ψ :=
  integral_nonneg (fun _ => abs_nonneg _)

/-- Genuine actual smoothed X cut norm, with its explicit finite epsilon
vertical error and all FTC/Fubini hypotheses discharged. -/
theorem smoothedGraphMap_x_norm_bound (ψ : CompactGraph) {B ε t : ℝ}
    (hB : ∀ q : Circle × Circle, |torusGraph ψ q| ≤ B) (hε : 0 < ε) (ht : 0 ≤ t) :
    ‖smoothedGraphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB hε (heisenbergX (0 : Fin 1) t)‖ ≤
      t*(torusIntrinsicMass ψ+ε*torusVerticalMass ψ) := by
  have hd : ∀ (w : State) (s : ℝ),
      HasDerivAt (fun r => graphRegularization (torusGraph ψ) ε (xAction r w))
        (smoothedXVelocity ψ ε (xAction s w)) s :=
    graphRegularization_x_hasDerivAt ψ ε
  have hc (w : State) : Continuous (fun s : ℝ => smoothedXVelocity ψ ε (xAction s w)) := by
    have hp : Continuous (fun s : ℝ => ((s,w) : ℝ × State)) :=
      continuous_id.prodMk continuous_const
    have hcomp := (smoothedXVelocity_along_continuous ψ ε).comp hp
    simpa only [Function.comp_def] using hcomp
  have heF : (fun w : State => graphRegularization (torusGraph ψ) ε (xAction t w)-
      graphRegularization (torusGraph ψ) ε (xAction 0 w)) =
        smoothedGraphDifference (torusGraph ψ) ε (heisenbergX (0 : Fin 1) t) := by
    funext w
    rw [xAction_zero]
    rfl
  have hF : Integrable (fun w : State => graphRegularization (torusGraph ψ) ε (xAction t w)-
      graphRegularization (torusGraph ψ) ε (xAction 0 w)) stateMeasure := by
    rw [heF]
    exact smoothedGraphDifference_integrable _ (torusGraph_continuous ψ).measurable hB hε _
  have hV := smoothedXVelocity_time_state_integrable ψ hε t
  have hC (s : ℝ) (_ : s ∈ Set.Ioc (0 : ℝ) t) :
      (∫ w : State, ‖smoothedXVelocity ψ ε (xAction s w)‖ ∂stateMeasure) ≤
        torusIntrinsicMass ψ+ε*torusVerticalMass ψ := by
    rw [smoothedXVelocity_action_norm_integral]
    exact smoothedXVelocity_integral ψ hε
  have hb := curve_integral_norm_le_const
    (fun s w => graphRegularization (torusGraph ψ) ε (xAction s w))
    (fun s w => smoothedXVelocity ψ ε (xAction s w)) t ht hd hc hF hV
    (torusIntrinsicMass ψ+ε*torusVerticalMass ψ) hC
  have hn : ‖smoothedGraphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB hε (heisenbergX (0 : Fin 1) t)‖ =
      ∫ w : State, ‖graphRegularization (torusGraph ψ) ε (xAction t w)-
        graphRegularization (torusGraph ψ) ε (xAction 0 w)‖ ∂stateMeasure := by
    rw [smoothedGraphMap,L1.norm_of_fun_eq_integral_norm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun w => congrArg norm (congrFun heF w).symm)
  exact hn.trans_le hb

lemma le_of_all_positive_scaled_errors {a b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b+ε*C) : a ≤ b := by
  by_contra hn
  have hab : b < a := lt_of_not_ge hn
  have hC1 : 0 < C+1 := by linarith
  let ε : ℝ := (a-b)/(2*(C+1))
  have hε : 0 < ε := by dsimp [ε];positivity
  have he : ε*(C+1) = (a-b)/2 := by dsimp [ε];field_simp [hC1.ne'] <;> ring
  have hb := h ε hε
  nlinarith only [he,hb,hε,hab]

/-- Actual unsmoothed X cut norm for nonnegative source times. The true
vertical smoothing error vanishes; no uniform vertical bound is assumed. -/
theorem graphMap_x_nonneg_norm_bound (ψ : CompactGraph) {B t : ℝ}
    (hB : ∀ q : Circle × Circle, |torusGraph ψ q| ≤ B) (ht : 0 ≤ t) :
    ‖graphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB (heisenbergX (0 : Fin 1) t)‖ ≤
      t*torusIntrinsicMass ψ := by
  let G := graphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB (heisenbergX (0 : Fin 1) t)
  have hZ := torusVerticalMass_nonneg ψ
  have hC : 0 ≤ t*torusVerticalMass ψ+2 := by positivity
  apply le_of_all_positive_scaled_errors hC
  intro ε hε
  let H := smoothedGraphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB hε (heisenbergX (0 : Fin 1) t)
  have htriangle : ‖G‖ ≤ ‖H‖+‖H-G‖ := by
    calc
      _ = ‖H-(H-G)‖ := by congr 1;abel
      _ ≤ _ := norm_sub_le _ _
  have hs := smoothedGraphMap_x_norm_bound ψ hB hε ht
  have he := smoothedGraphMap_error (torusGraph ψ) (torusGraph_continuous ψ).measurable hB hε (heisenbergX (0 : Fin 1) t)
  calc
    _ ≤ ‖H‖+‖H-G‖ := htriangle
    _ ≤ t*(torusIntrinsicMass ψ+ε*torusVerticalMass ψ)+2*ε := add_le_add hs he
    _ = _ := by ring

#print axioms smoothedGraphMap_x_norm_bound
#print axioms le_of_all_positive_scaled_errors
#print axioms graphMap_x_nonneg_norm_bound

end
end RicciVerification.L1Endpoint
