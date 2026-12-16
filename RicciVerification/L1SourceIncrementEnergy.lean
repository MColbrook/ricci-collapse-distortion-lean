module

public import RicciVerification.L1SourceIncrementBounds

/-! Actual diagonal L2 bounds for the constructed source increments on
the genuine Euclidean unit patch. The pointwise bound, actual support,
finite product Lebesgue area and true integrability are discharged. This
does not bound cross-scale pairings or the energy of their sum. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceStageIncrement_integrable (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) :
    Integrable (sourceStageIncrement α ρ hα hρ i) :=
  intrinsicIncrement_integrable ((sourceGraph α ρ hα hρ i).smooth.of_le (by simp))
    ((gridBumpSum_contDiff _ _ _ _).of_le (by simp))
    (gridBumpSum_hasCompactSupport _ (pow_pos hρ i)
      (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) _)

/-- Actual square integrability follows from the actual bounded L1
increment; no finite-measure claim is made for the whole plane. -/
theorem sourceStageIncrement_sq_integrable (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) :
    Integrable (fun q : ℝ × ℝ => (sourceStageIncrement α ρ hα hρ i q)^2) := by
  let f := sourceStageIncrement α ρ hα hρ i
  let D : ℝ := 15*C/(α : ℝ)^2
  have hf : Integrable f := sourceStageIncrement_integrable α ρ hα hρ i
  have hd : Integrable (fun q => D*‖f q‖) := hf.norm.const_mul D
  apply hd.mono' (hf.aestronglyMeasurable.pow 2)
  apply Filter.Eventually.of_forall
  intro q
  have hh := mul_le_mul_of_nonneg_right
    (sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q) (abs_nonneg (f q))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  change (f q)^2 ≤ D*|f q|
  nlinarith only [hh,sq_abs (f q)]

/-- The diagonal contribution is at most225C²/alpha⁴, independently of
stage, rho, or the number of cells; all quantities are actual integrals. -/
theorem sourceStageIncrement_l2_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) :
    (∫ q : ℝ × ℝ, (sourceStageIncrement α ρ hα hρ i q)^2) ≤ (15*C/(α : ℝ)^2)^2 := by
  classical
  let f := sourceStageIncrement α ρ hα hρ i
  let D : ℝ := 15*C/(α : ℝ)^2
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hD : 0 ≤ D := by dsimp [D];positivity
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol : (volume : Measure (ℝ × ℝ)) U = 1 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    norm_num [U]
  have hd : Integrable (U.indicator (fun _ : ℝ × ℝ => D^2)) :=
    (integrableOn_const (by rw [hvol];norm_num)).integrable_indicator hU
  have hf := sourceStageIncrement_sq_integrable C hC hβx hβz α ρ hα hρ hρ2 hscale i
  calc
    _ ≤ ∫ q : ℝ × ℝ, U.indicator (fun _ => D^2) q := by
      apply integral_mono hf hd
      intro q
      by_cases hq : q ∈ U
      · rw [Set.indicator_of_mem hq]
        have hh := pow_le_pow_left₀ (abs_nonneg (f q))
          (sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q) 2
        simpa only [sq_abs] using hh
      · have hz : f q = 0 := by
          by_contra hn
          exact hq (sourceStageIncrement_support_unit α ρ hα hρ i hn)
        rw [Set.indicator_of_notMem hq]
        change (f q)^2 ≤ 0
        rw [hz]
        norm_num
    _ = D^2 := by
      rw [integral_indicator hU,integral_const]
      simp only [Measure.real,Measure.restrict_apply_univ,hvol,ENNReal.toReal_one,smul_eq_mul,one_mul]

#print axioms sourceStageIncrement_integrable
#print axioms sourceStageIncrement_sq_integrable
#print axioms sourceStageIncrement_l2_bound

end
end RicciVerification.L1Endpoint
