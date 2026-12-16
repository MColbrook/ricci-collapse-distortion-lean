module

public import RicciVerification.L1PeriodicCentral
public import RicciVerification.L1SmoothTransition

/-! Explicit smooth regularization of the actual half-line indicators.
The L1 error is at most ε by an actual interval-measure estimate. This
permits removal of regularization in the graph horizontal bound without
assuming a perimeter formula or a distributional chain rule. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory Set
namespace RicciVerification.L1Endpoint
noncomputable section

def smoothedFiber (ε a b : ℝ) : ℝ := Real.smoothTransition ((b-a)/ε)
def scaledTransitionKernel (ε a b : ℝ) : ℝ := transitionKernel ((b-a)/ε)/ε

lemma smoothedFiber_continuous (ε a : ℝ) : Continuous (smoothedFiber ε a) := by
  unfold smoothedFiber
  fun_prop

lemma smoothedFiber_mem (ε a b : ℝ) : smoothedFiber ε a b ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma smoothedFiber_hasDerivAt (ε a b : ℝ) :
    HasDerivAt (smoothedFiber ε a) (scaledTransitionKernel ε a b) b := by
  have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by norm_num) ((b-a)/ε)).hasDerivAt
  change HasDerivAt (fun x : ℝ => Real.smoothTransition ((x-a)/ε))
    (deriv Real.smoothTransition ((b-a)/ε)/ε) b
  simpa only [Function.comp_def,id,one_div,mul_comm,mul_one,div_eq_mul_inv] using
    hd.comp b (((hasDerivAt_id b).sub_const a).div_const ε)

lemma fiberIndicator_measurable (a : ℝ) : Measurable (fiberIndicator a) := by
  classical
  exact measurable_const.ite measurableSet_Ioi measurable_const

lemma smoothedFiber_error_norm_le_one (ε a b : ℝ) :
    ‖smoothedFiber ε a b-fiberIndicator a b‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  have hh := smoothedFiber_mem ε a b
  by_cases hb : a < b
  · simp only [fiberIndicator,if_pos hb]
    constructor <;> linarith [hh.1,hh.2]
  · simp only [fiberIndicator,if_neg hb]
    constructor <;> linarith [hh.1,hh.2]

lemma smoothedFiber_error_zero_off {ε : ℝ} (hε : 0 < ε) (a : ℝ) {b : ℝ}
    (hb : b ∉ Icc a (a+ε)) : smoothedFiber ε a b-fiberIndicator a b = 0 := by
  have hh : b < a ∨ a+ε < b := by simpa only [mem_Icc,not_and_or,not_le] using hb
  rcases hh with hh | hh
  · have harg : (b-a)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have hb' : ¬a < b := by linarith
    simp only [smoothedFiber,Real.smoothTransition.zero_of_nonpos harg,
      fiberIndicator,if_neg hb',sub_self]
  · have harg : 1 ≤ (b-a)/ε := (le_div_iff₀ hε).2 (by linarith)
    have hb' : a < b := by linarith
    simp only [smoothedFiber,Real.smoothTransition.one_of_one_le harg,
      fiberIndicator,if_pos hb',sub_self]

lemma smoothedFiber_error_domination {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ‖smoothedFiber ε a b-fiberIndicator a b‖ ≤
      (Icc a (a+ε)).indicator (fun _ : ℝ => (1 : ℝ)) b := by
  classical
  by_cases hb : b ∈ Icc a (a+ε)
  · simpa only [Set.indicator_of_mem hb] using smoothedFiber_error_norm_le_one ε a b
  · rw [smoothedFiber_error_zero_off hε a hb,norm_zero,Set.indicator_of_notMem hb]

lemma smoothedFiber_error_integrable {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun b => smoothedFiber ε a b-fiberIndicator a b) := by
  have hd : Integrable ((Icc a (a+ε)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const (by finiteness : volume (Icc a (a+ε)) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  exact hd.mono'
    ((smoothedFiber_continuous ε a).measurable.sub (fiberIndicator_measurable a)).aestronglyMeasurable
    (Filter.Eventually.of_forall (smoothedFiber_error_domination hε a))

/-- Genuine L1 convergence with the explicit error ε, uniform in the
half-line threshold a. -/
theorem smoothedFiber_error_integral {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (∫ b : ℝ, ‖smoothedFiber ε a b-fiberIndicator a b‖) ≤ ε := by
  have hd : Integrable ((Icc a (a+ε)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const (by finiteness : volume (Icc a (a+ε)) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  calc
    _ ≤ ∫ b : ℝ, (Icc a (a+ε)).indicator (fun _ : ℝ => (1 : ℝ)) b :=
      integral_mono (smoothedFiber_error_integrable hε a).norm hd
        (smoothedFiber_error_domination hε a)
    _ = ε := by
      rw [integral_indicator measurableSet_Icc,integral_const]
      simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hε.le]

#print axioms smoothedFiber_hasDerivAt
#print axioms smoothedFiber_error_integrable
#print axioms smoothedFiber_error_integral

end
end RicciVerification.L1Endpoint
