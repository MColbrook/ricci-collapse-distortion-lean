module

public import RicciVerification.L1PeriodicCut
public import Mathlib.MeasureTheory.Integral.Prod

/-! Exact central and Y-axis L1 distances for the actual periodic graph
cut map. These follow from interval measures and Fubini, not an assumed
cut-metric realization. The later special-graph oscillation bounds and
horizontal X bound are distinct obligations. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory Set
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def fiberIndicator (a y : ℝ) : ℝ := if a < y then 1 else 0

lemma fiber_integral_ordered (a b : ℝ) (hab : a ≤ b) :
    (∫ y : ℝ, ‖fiberIndicator a y-fiberIndicator b y‖) = b-a := by
  classical
  have he (y : ℝ) : ‖fiberIndicator a y-fiberIndicator b y‖ =
      (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y := by
    by_cases ha : a < y
    · by_cases hb : b < y
      · have hy : y ∉ Ioc a b := by intro hh; linarith [hh.2]
        norm_num [fiberIndicator,ha,hb,hy]
      · have hy : y ∈ Ioc a b := ⟨ha,le_of_not_gt hb⟩
        norm_num [fiberIndicator,ha,hb,hy]
    · have hb : ¬b < y := by linarith
      have hy : y ∉ Ioc a b := fun hh => ha hh.1
      norm_num [fiberIndicator,ha,hb,hy]
  calc
    _ = ∫ y : ℝ, (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = b-a := by
      rw [integral_indicator measurableSet_Ioc,integral_const]
      simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The actual L1 difference of two half-lines is their threshold distance. -/
theorem fiber_integral_norm_difference (a b : ℝ) :
    (∫ y : ℝ, ‖fiberIndicator a y-fiberIndicator b y‖) = |a-b| := by
  by_cases hab : a ≤ b
  · rw [fiber_integral_ordered a b hab,abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    calc
      _ = ∫ y : ℝ, ‖fiberIndicator b y-fiberIndicator a y‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => norm_sub_rev _ _)
      _ = a-b := fiber_integral_ordered b a hba
      _ = _ := (abs_of_nonneg (sub_nonneg.mpr hba)).symm

@[simp] lemma graphIndicator_mk (ψ : Circle × Circle → ℝ) (b : ℝ) (q : Circle × Circle) :
    graphIndicator ψ (b,q) = fiberIndicator (ψ q) b := by
  classical
  simp [graphIndicator,graphEpigraph,fiberIndicator,Set.indicator_apply]

/-- Genuine central displacement: exactly the periodic vertical
oscillation of the graph, integrated over the actual unit torus. -/
theorem graphMap_norm_central (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hBound : ∀ q, |ψ q| ≤ B) (t : ℝ) :
    ‖graphMap ψ hψ hBound (heisenbergZ 1 t)‖ =
      ∫ q : Circle × Circle, |ψ (q.1,q.2+(t : Circle))-ψ q|
        ∂((volume : Measure Circle).prod (volume : Measure Circle)) := by
  rw [graphMap,L1.norm_of_fun_eq_integral_norm]
  have hf := (graphDifference_integrable ψ hψ hBound (heisenbergZ 1 t)).norm
  rw [stateMeasure] at hf ⊢
  rw [integral_prod_symm _ hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    simpa only [graphDifference,action_central,graphIndicator_mk] using
      fiber_integral_norm_difference (ψ (q.1,q.2+(t : Circle))) (ψ q)

lemma fiberIndicator_translate (a t y : ℝ) :
    fiberIndicator a (y+t) = fiberIndicator (a-t) y := by
  classical
  simp [fiberIndicator,sub_lt_iff_lt_add]

/-- The horizontal Y direction has exact L1 speed one, independently of
which bounded measurable periodic graph is used. -/
theorem graphMap_norm_y (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hBound : ∀ q, |ψ q| ≤ B) (t : ℝ) :
    ‖graphMap ψ hψ hBound (heisenbergY (0 : Fin 1) t)‖ = |t| := by
  rw [graphMap,L1.norm_of_fun_eq_integral_norm]
  have hf := (graphDifference_integrable ψ hψ hBound (heisenbergY (0 : Fin 1) t)).norm
  rw [stateMeasure] at hf ⊢
  rw [integral_prod_symm _ hf]
  have he (q : Circle × Circle) :
      (∫ b : ℝ, ‖graphDifference ψ (heisenbergY (0 : Fin 1) t) (b,q)‖) = |t| := by
    simp only [graphDifference,action_y,graphIndicator_mk,fiberIndicator_translate]
    rw [fiber_integral_norm_difference]
    have hp : (ψ q-t)-ψ q = -t := by ring
    rw [hp,abs_neg]
  calc
    _ = ∫ _q : Circle × Circle, |t| ∂((volume : Measure Circle).prod (volume : Measure Circle)) :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = |t| := by
      rw [integral_const]
      simp [Measure.real,← univ_prod_univ,Measure.prod_prod,AddCircle.measure_univ]

#print axioms fiber_integral_norm_difference
#print axioms graphMap_norm_central
#print axioms graphMap_norm_y

end
end RicciVerification.L1Endpoint
