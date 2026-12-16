module

public import RicciVerification.L1PeriodicCut
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Actual finite families of dilated graph cuts in one scalar L1 space.
The target uses genuine counting measure times the invariant source state
measure; all integrability, norm sums and relative invariance are proved.
Finite geometric dilation nets will replace continuous dilation averaging,
with an absolute number of components once the source rho is fixed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def dilationStateMeasure (J : ℕ) : Measure (Fin J × State) :=
  (Measure.count : Measure (Fin J)).prod stateMeasure
instance (J : ℕ) : SigmaFinite (dilationStateMeasure J) := by
  unfold dilationStateMeasure
  infer_instance

def finiteDilationDifference {J : ℕ} (ψ : Circle × Circle → ℝ)
    (scales : Fin J → ℝ) (g : HeisenbergPoint 1) (p : Fin J × State) : ℝ :=
  graphDifference ψ (heisenbergDilation (scales p.1) g) p.2

lemma finiteDilationDifference_measurable {J : ℕ} (ψ : Circle × Circle → ℝ)
    (hψ : Measurable ψ) (scales : Fin J → ℝ) (g : HeisenbergPoint 1) :
    Measurable (finiteDilationDifference ψ scales g) :=
  measurable_from_prod_countable_right
    (fun j => graphDifference_measurable ψ hψ (heisenbergDilation (scales j) g))

/-- Genuine integrability in the actual single scalar L1 target. -/
theorem finiteDilationDifference_integrable {J : ℕ} (ψ : Circle × Circle → ℝ)
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ q, |ψ q| ≤ B)
    (scales : Fin J → ℝ) (g : HeisenbergPoint 1) :
    Integrable (finiteDilationDifference ψ scales g) (dilationStateMeasure J) := by
  apply (integrable_prod_iff (μ := (Measure.count : Measure (Fin J)))
    (ν := stateMeasure) (finiteDilationDifference_measurable ψ hψ scales g).aestronglyMeasurable).2
  exact ⟨Filter.Eventually.of_forall (fun j => graphDifference_integrable ψ hψ hB
    (heisenbergDilation (scales j) g)),Integrable.of_finite⟩

def finiteDilationMap {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g : HeisenbergPoint 1) :
    (Fin J × State) →₁[dilationStateMeasure J] ℝ :=
  (finiteDilationDifference_integrable ψ hψ hB scales g).toL1
    (finiteDilationDifference ψ scales g)

lemma finiteDilationMap_ae {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g : HeisenbergPoint 1) :
    finiteDilationMap ψ hψ hB scales g =ᵐ[dilationStateMeasure J]
      finiteDilationDifference ψ scales g :=
  (finiteDilationDifference_integrable ψ hψ hB scales g).coeFn_toL1

/-- The actual target norm is the exact sum of the actual component norms. -/
theorem finiteDilationMap_norm_eq_sum {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g : HeisenbergPoint 1) :
    ‖finiteDilationMap ψ hψ hB scales g‖ =
      ∑ j : Fin J, ‖graphMap ψ hψ hB (heisenbergDilation (scales j) g)‖ := by
  rw [finiteDilationMap,L1.norm_of_fun_eq_integral_norm]
  have hf := (finiteDilationDifference_integrable ψ hψ hB scales g).norm
  rw [dilationStateMeasure] at hf ⊢
  rw [integral_prod _ hf,integral_count]
  apply Finset.sum_congr rfl
  intro j _
  exact (L1.norm_of_fun_eq_integral_norm
    (graphDifference_integrable ψ hψ hB (heisenbergDilation (scales j) g))).symm

lemma graphMap_norm_sub_eq_difference_integral (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (g h : HeisenbergPoint 1) :
    ‖graphMap ψ hψ hB h-graphMap ψ hψ hB g‖ =
      ∫ w : State, ‖graphDifference ψ h w-graphDifference ψ g w‖ ∂stateMeasure := by
  rw [graphMap_norm_sub_eq ψ hψ hB]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    change |graphIndicator ψ (action h w)-graphIndicator ψ (action g w)| =
      ‖graphDifference ψ h w-graphDifference ψ g w‖
    rw [Real.norm_eq_abs]
    congr 1
    unfold graphDifference
    ring)

/-- Exact norm sum for pairs, with actual L1 representatives and actual
Fubini integrability discharged, including the empty-component case. -/
theorem finiteDilationMap_norm_sub_eq_sum {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g h : HeisenbergPoint 1) :
    ‖finiteDilationMap ψ hψ hB scales h-finiteDilationMap ψ hψ hB scales g‖ =
      ∑ j : Fin J, ‖graphMap ψ hψ hB (heisenbergDilation (scales j) h)-
        graphMap ψ hψ hB (heisenbergDilation (scales j) g)‖ := by
  rw [L1.norm_eq_integral_norm]
  have hf := ((finiteDilationDifference_integrable ψ hψ hB scales h).sub
    (finiteDilationDifference_integrable ψ hψ hB scales g)).norm
  change Integrable (fun p : Fin J × State =>
    ‖finiteDilationDifference ψ scales h p-finiteDilationDifference ψ scales g p‖)
    (dilationStateMeasure J) at hf
  calc
    _ = ∫ p : Fin J × State, ‖finiteDilationDifference ψ scales h p-
        finiteDilationDifference ψ scales g p‖ ∂dilationStateMeasure J := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (finiteDilationMap ψ hψ hB scales h)
        (finiteDilationMap ψ hψ hB scales g),finiteDilationMap_ae ψ hψ hB scales h,
        finiteDilationMap_ae ψ hψ hB scales g] with p hs hh hg
      simp only [Pi.sub_apply] at hs
      rw [hs,hh,hg]
    _ = ∑ j : Fin J, ∫ w : State, ‖graphDifference ψ (heisenbergDilation (scales j) h) w-
        graphDifference ψ (heisenbergDilation (scales j) g) w‖ ∂stateMeasure := by
      rw [dilationStateMeasure] at hf ⊢
      rw [integral_prod _ hf,integral_count]
      rfl
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      (graphMap_norm_sub_eq_difference_integral ψ hψ hB _ _).symm)

lemma heisenbergDilation_inv_eq (s : ℝ) (g : HeisenbergPoint 1) :
    heisenbergDilation s (heisenbergInv g) = heisenbergInv (heisenbergDilation s g) := by
  calc
    _ = heisenbergMul (heisenbergDilation s (heisenbergInv g)) (heisenbergIdentity 1) :=
      (heisenbergMul_identity _).symm
    _ = heisenbergMul (heisenbergDilation s (heisenbergInv g))
        (heisenbergMul (heisenbergDilation s g) (heisenbergInv (heisenbergDilation s g))) := by
      rw [heisenbergMul_inv]
    _ = heisenbergMul
        (heisenbergMul (heisenbergDilation s (heisenbergInv g)) (heisenbergDilation s g))
        (heisenbergInv (heisenbergDilation s g)) := (heisenbergMul_assoc _ _ _).symm
    _ = _ := by
      rw [←heisenbergDilation_mul,heisenbergInv_mul,heisenbergDilation_identity,heisenbergIdentity_mul]

/-- Genuine left-invariant relative norm in the constructed scalar L1
space, using the proved source dilation homomorphisms and actual actions. -/
theorem finiteDilationMap_norm_sub_eq_relative {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g h : HeisenbergPoint 1) :
    ‖finiteDilationMap ψ hψ hB scales h-finiteDilationMap ψ hψ hB scales g‖ =
      ‖finiteDilationMap ψ hψ hB scales (heisenbergMul (heisenbergInv g) h)‖ := by
  rw [finiteDilationMap_norm_sub_eq_sum,finiteDilationMap_norm_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [graphMap_norm_sub_eq_relative ψ hψ hB,heisenbergDilation_mul,heisenbergDilation_inv_eq]

#print axioms finiteDilationDifference_integrable
#print axioms finiteDilationMap_norm_eq_sum
#print axioms finiteDilationMap_norm_sub_eq_sum
#print axioms heisenbergDilation_inv_eq
#print axioms finiteDilationMap_norm_sub_eq_relative

end
end RicciVerification.L1Endpoint
