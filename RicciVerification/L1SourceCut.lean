module

public import RicciVerification.L1CutHorizontal
public import RicciVerification.L1CentralSqrt
public import RicciVerification.L1SourceGoodBand

/-! One actual family of scalar L1 graph cuts with absolute horizontal
speed, global square-root central upper bounds and genuine positive-width
central lower bands. All graphs, measures, actions and L1 classes are the
already constructed source objects; all numerical estimates are proved. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def sourceCutMap (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ) (n : ℕ)
    (g : HeisenbergPoint 1) : State →₁[stateMeasure] ℝ :=
  graphMap (torusGraph (sourceGraph α ρ hα hρ n))
    (torusGraph_continuous _).measurable (sourceTorusGraph_height α ρ hα hρ hρ2 n) g

/-- Genuine simultaneous estimates for one actual source cut family.
The constants and rho are fixed before alpha and every shift. The map
is still a pseudometric until finite dilation coverage and horizontal
coordinates are adjoined; no endpoint embedding is asserted here. -/
theorem sourceCut_absolute_estimates : ∃ ρ : ℕ, 2 ≤ ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (α : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ), 2 ≤ α →
      torusIntrinsicMass (sourceGraph α ρ hα hρ (α^4)) ≤ K ∧
      (∀ t : ℝ, ‖sourceCutMap α ρ hα hρ hρ2 (α^4) (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|) ∧
      (∀ t : ℝ, ‖sourceCutMap α ρ hα hρ hρ2 (α^4) (heisenbergY (0 : Fin 1) t)‖ = |t|) ∧
      (∀ t : ℝ, ‖sourceCutMap α ρ hα hρ hρ2 (α^4) (heisenbergZ 1 t)‖ ≤
        (K/(α : ℝ))*Real.sqrt |t|) ∧
      ∀ (i : ℕ) (t : ℝ), i < α^4 →
        (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ t →
        t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2 →
        (1/1152 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
          ‖sourceCutMap α ρ hα hρ hρ2 (α^4) (heisenbergZ 1 t)‖ := by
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
  let B : ℝ := 14*C/(ρ : ℝ)+4*(ρ : ℝ)+4
  let K : ℝ := sourceEnergyCoefficient C+B+2
  have hB : 0 < B := by dsimp [B];positivity
  have hK : 0 < K := by dsimp [K];linarith
  have hEK : sourceEnergyCoefficient C+1 ≤ K := by dsimp [K];linarith
  have hBK : B ≤ K := by dsimp [K];linarith
  refine ⟨ρ,hρ2,K,hK,?_⟩
  intro α hα hρ hρ2' hα2
  have henergy := sourceIntrinsicEnergy_uniform C hCpos.le hβx hβz hβzz hβxz hβxx
    α ρ hα hρ hρ2' hs hρ3 (i := α^4) le_rfl
  have hI : torusIntrinsicMass (sourceGraph α ρ hα hρ (α^4)) ≤ K :=
    (torusIntrinsicDerivative_l1_le_energy _).trans ((add_le_add henergy le_rfl).trans hEK)
  refine ⟨hI,?_,?_,?_,?_⟩
  · intro t
    have hb := graphMap_x_norm_bound (sourceGraph α ρ hα hρ (α^4))
      (sourceTorusGraph_height α ρ hα hρ hρ2' (α^4)) (t := t)
    exact hb.trans ((mul_le_mul_of_nonneg_left hI (abs_nonneg t)).trans_eq (by ring))
  · intro t
    exact graphMap_norm_y _ (torusGraph_continuous _).measurable
      (sourceTorusGraph_height α ρ hα hρ hρ2' (α^4)) t
  · intro t
    change ‖graphMap _ _ _ (heisenbergZ 1 t)‖ ≤ _
    rw [graphMap_norm_central]
    have hb := sourceTorusOscillation_sqrt_upper C hCpos.le hβx hβz
      α ρ hα hρ hρ2' hs (α^4) t
    exact hb.trans ((mul_le_mul_of_nonneg_right hBK (by positivity)).trans_eq (by ring))
  · intro i t hi htlo hthi
    change _ ≤ ‖graphMap _ _ _ (heisenbergZ 1 t)‖
    rw [graphMap_norm_central]
    exact sourceTorusOscillation_band_lower C hCpos.le hβx hβz α ρ hα hα2 hρ hρ2' hs hsmall hlarge
      (show i+1 ≤ α^4 by omega) htlo hthi

#print axioms sourceCutMap
#print axioms sourceCut_absolute_estimates

end
end RicciVerification.L1Endpoint
