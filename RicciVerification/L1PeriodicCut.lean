module

public import RicciVerification.L1PeriodicAction
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Genuine L1 cut maps from bounded measurable periodic graphs.
The map is constructed as an actual L1 class. Integrability is proved
by a finite cylinder bound, and invariance uses the proved source action.
This is the elementary cut part of Naor--Young's constructive endpoint
route; no special bumpy graph or endpoint distortion estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory Set
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

variable (ψ : Circle × Circle → ℝ)

def graphEpigraph : Set State := {w | ψ w.2 < w.1}
def graphIndicator : State → ℝ := (graphEpigraph ψ).indicator (fun _ => 1)
def graphDifference (g : HeisenbergPoint 1) (w : State) : ℝ :=
  graphIndicator ψ (action g w)-graphIndicator ψ w

lemma graphIndicator_measurable (hψ : Measurable ψ) : Measurable (graphIndicator ψ) := by
  have hs : MeasurableSet (graphEpigraph ψ) :=
    measurableSet_lt (hψ.comp measurable_snd) measurable_fst
  exact measurable_const.indicator hs

lemma graphDifference_measurable (hψ : Measurable ψ) (g : HeisenbergPoint 1) :
    Measurable (graphDifference ψ g) :=
  ((graphIndicator_measurable ψ hψ).comp (continuous_action g).measurable).sub
    (graphIndicator_measurable ψ hψ)

lemma graphDifference_norm_le_one (g : HeisenbergPoint 1) (w : State) :
    ‖graphDifference ψ g w‖ ≤ 1 := by
  classical
  simp only [graphDifference,graphIndicator,Set.indicator_apply]
  split_ifs <;> norm_num

def graphStrip (B : ℝ) (g : HeisenbergPoint 1) : Set State :=
  Icc (-B-|g.y 0|) (B+|g.y 0|) ×ˢ (univ : Set (Circle × Circle))

lemma graphStrip_measurable (B : ℝ) (g : HeisenbergPoint 1) :
    MeasurableSet (graphStrip B g) := measurableSet_Icc.prod MeasurableSet.univ

lemma graphStrip_finite (B : ℝ) (g : HeisenbergPoint 1) :
    stateMeasure (graphStrip B g) ≠ ∞ := by
  unfold stateMeasure graphStrip
  rw [Measure.prod_prod]
  finiteness

/-- The nonintegrable epigraph indicators have an integrable difference:
outside this actual finite-measure cylinder the two indicator values agree. -/
lemma graphDifference_eq_zero_off_strip {B : ℝ}
    (hBound : ∀ q, |ψ q| ≤ B) (g : HeisenbergPoint 1) {w : State}
    (hw : w ∉ graphStrip B g) : graphDifference ψ g w = 0 := by
  classical
  have hlo (q : Circle × Circle) : -B ≤ ψ q := (abs_le.mp (hBound q)).1
  have hhi (q : Circle × Circle) : ψ q ≤ B := (abs_le.mp (hBound q)).2
  by_cases hb : w.1 < -B-|g.y 0|
  · have h0 : w ∉ graphEpigraph ψ := by
      change ¬ψ w.2 < w.1
      linarith [hlo w.2,abs_nonneg (g.y 0)]
    have h1 : action g w ∉ graphEpigraph ψ := by
      change ¬ψ (action g w).2 < w.1+g.y 0
      linarith [hlo (action g w).2,le_abs_self (g.y 0)]
    simp [graphDifference,graphIndicator,h0,h1]
  · have hb' : B+|g.y 0| < w.1 := by
      by_contra hh
      apply hw
      exact ⟨⟨le_of_not_gt hb,le_of_not_gt hh⟩,mem_univ _⟩
    have h0 : w ∈ graphEpigraph ψ := by
      change ψ w.2 < w.1
      linarith [hhi w.2,abs_nonneg (g.y 0)]
    have h1 : action g w ∈ graphEpigraph ψ := by
      change ψ (action g w).2 < w.1+g.y 0
      linarith [hhi (action g w).2,neg_abs_le (g.y 0)]
    simp [graphDifference,graphIndicator,h0,h1]

/-- Actual L1 integrability from the proved finite support and bound. -/
theorem graphDifference_integrable (hψ : Measurable ψ) {B : ℝ}
    (hBound : ∀ q, |ψ q| ≤ B) (g : HeisenbergPoint 1) :
    Integrable (graphDifference ψ g) stateMeasure := by
  classical
  have hdom : Integrable ((graphStrip B g).indicator (fun _ : State => (1 : ℝ))) stateMeasure :=
    (integrableOn_const (graphStrip_finite B g)).integrable_indicator (graphStrip_measurable B g)
  apply hdom.mono' (graphDifference_measurable ψ hψ g).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  by_cases hw : w ∈ graphStrip B g
  · simpa only [Set.indicator_of_mem hw] using graphDifference_norm_le_one ψ g w
  · rw [graphDifference_eq_zero_off_strip ψ hBound g hw,norm_zero,Set.indicator_of_notMem hw]

/-- The actual L1 cut embedding (a pseudometric until special graphs and
additional horizontal coordinates are supplied). -/
def graphMap (hψ : Measurable ψ) {B : ℝ} (hBound : ∀ q, |ψ q| ≤ B)
    (g : HeisenbergPoint 1) : State →₁[stateMeasure] ℝ :=
  (graphDifference_integrable ψ hψ hBound g).toL1 (graphDifference ψ g)

lemma graphMap_ae (hψ : Measurable ψ) {B : ℝ} (hBound : ∀ q, |ψ q| ≤ B)
    (g : HeisenbergPoint 1) : graphMap ψ hψ hBound g =ᵐ[stateMeasure] graphDifference ψ g :=
  (graphDifference_integrable ψ hψ hBound g).coeFn_toL1

/-- The target norm is the actual cut-distance integral. -/
theorem graphMap_norm_sub_eq (hψ : Measurable ψ) {B : ℝ} (hBound : ∀ q, |ψ q| ≤ B)
    (g h : HeisenbergPoint 1) :
    ‖graphMap ψ hψ hBound h-graphMap ψ hψ hBound g‖ =
      ∫ w, |graphIndicator ψ (action h w)-graphIndicator ψ (action g w)| ∂stateMeasure := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (graphMap ψ hψ hBound h) (graphMap ψ hψ hBound g),
    graphMap_ae ψ hψ hBound h,graphMap_ae ψ hψ hBound g] with w hs hh hg
  simp only [Pi.sub_apply] at hs
  rw [hs,hh,hg,Real.norm_eq_abs]
  congr 1
  unfold graphDifference
  ring

lemma graphDifference_relative (g h : HeisenbergPoint 1) (w : State) :
    graphDifference ψ (heisenbergMul (heisenbergInv g) h) (action g w) =
      graphIndicator ψ (action h w)-graphIndicator ψ (action g w) := by
  have ha : action (heisenbergMul (heisenbergInv g) h) (action g w) = action h w := by
    rw [← action_mul,← heisenbergMul_assoc,heisenbergMul_inv,heisenbergIdentity_mul]
  simp only [graphDifference,ha]

/-- Exact source left-invariant displacement formula, established by the
proved measure-preserving action rather than assumed cut invariance. -/
theorem graphMap_norm_sub_eq_relative (hψ : Measurable ψ) {B : ℝ}
    (hBound : ∀ q, |ψ q| ≤ B) (g h : HeisenbergPoint 1) :
    ‖graphMap ψ hψ hBound h-graphMap ψ hψ hBound g‖ =
      ‖graphMap ψ hψ hBound (heisenbergMul (heisenbergInv g) h)‖ := by
  rw [graphMap_norm_sub_eq ψ hψ hBound]
  let δ := heisenbergMul (heisenbergInv g) h
  have hmp : MeasurePreserving (actionMeasurableEquiv g) stateMeasure stateMeasure :=
    action_measurePreserving g
  calc
    _ = ∫ w, |graphDifference ψ δ (action g w)| ∂stateMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        simpa only [δ] using (congrArg abs (graphDifference_relative ψ g h w)).symm
    _ = ∫ w, |graphDifference ψ δ w| ∂stateMeasure := by
      have hfun (w : State) : actionMeasurableEquiv g w = action g w := rfl
      simpa only [hfun] using
        hmp.integral_comp' (fun w : State => |graphDifference ψ δ w|)
    _ = _ := by
      symm
      simpa only [graphMap,Real.norm_eq_abs] using
        L1.norm_of_fun_eq_integral_norm (graphDifference_integrable ψ hψ hBound δ)

#print axioms graphDifference_integrable
#print axioms graphMap_norm_sub_eq
#print axioms graphMap_norm_sub_eq_relative

end
end RicciVerification.L1Endpoint
