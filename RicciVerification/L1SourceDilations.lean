module

public import RicciVerification.L1SourceCut
public import RicciVerification.L1DilationBounds

/-! One genuine absolute finite-dilation family of actual scalar L1 maps.
The true bumpy source graphs, their checked horizontal and central bounds,
and the proved finite geometric net discharge every analytic estimate.
Constants, rho and the finite number of components precede every alpha. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Actual source cut maps after a fixed finite dilation net, with genuine
invariance and all-axis bounds. This is a proved supplier for the final
finite endpoint construction, not yet an injective configuration map. -/
theorem source_absolute_dilation_family : ∃ ρ : ℕ, 2 ≤ ρ ∧ ∃ J : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (α : ℕ), 2 ≤ α → ∃ F : HeisenbergPoint 1 →
        (Fin (J+1) × State) →₁[dilationStateMeasure (J+1)] ℝ,
      (∀ g h, ‖F h-F g‖ = ‖F (heisenbergMul (heisenbergInv g) h)‖) ∧
      (∀ g h, ‖F (heisenbergMul g h)‖ ≤ ‖F g‖+‖F h‖) ∧
      (∀ g, ‖F (heisenbergInv g)‖ = ‖F g‖) ∧
      (∀ t : ℝ, ‖F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|) ∧
      (∀ t : ℝ, ‖F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t|) ∧
      (∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ ≤ (K/(α : ℝ))*Real.sqrt |t|) ∧
      (∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ = ‖F (heisenbergZ 1 |t|)‖) ∧
      ∀ t : ℝ, 0 < t → (α : ℝ)^2*t ≤ (2/5 : ℝ) →
        (2/5 : ℝ)/((ρ : ℝ)^2)^(α^4) < (α : ℝ)^2*t →
        (1/(1152*(α : ℝ)))*Real.sqrt t ≤ ‖F (heisenbergZ 1 t)‖ := by
  obtain ⟨ρ,hρ2,k,hk,hall⟩ := sourceCut_absolute_estimates
  have hρ : 0 < ρ := by omega
  have hr : (1 : ℝ) < ρ := by exact_mod_cast (show 1 < ρ by omega)
  obtain ⟨J,hJpos,hJ⟩ := exists_endpoint_dilation_net hr
  let scales : Fin (J+1) → ℝ := fun j => (11/10 : ℝ)^j.val
  let S : ℝ := dilationScaleMass scales
  have hS : 0 ≤ S := dilationScaleMass_nonneg scales
  let K : ℝ := S*k+S+1
  have hK : 0 < K := by dsimp [K];positivity
  have hSK : S*k ≤ K := by dsimp [K];linarith
  have hSY : S ≤ K := by dsimp [K];nlinarith
  refine ⟨ρ,hρ2,J,K,hK,?_⟩
  intro α hα2
  have hα : 0 < α := by omega
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  let ψ := sourceGraph α ρ hα hρ (α^4)
  let hb := sourceTorusGraph_height α ρ hα hρ hρ2 (α^4)
  let F : HeisenbergPoint 1 → (Fin (J+1) × State) →₁[dilationStateMeasure (J+1)] ℝ :=
    finiteDilationMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hb scales
  obtain ⟨hI,hX,hY,hZ,hband⟩ := hall α hα hρ hρ2 hα2
  refine ⟨F,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact finiteDilationMap_norm_sub_eq_relative _ _ hb scales
  · exact finiteDilationMap_norm_mul_le _ _ hb scales
  · exact finiteDilationMap_norm_inv _ _ hb scales
  · intro t
    have hh := finiteDilationMap_x_bound ψ hb scales t
    have h1 := mul_le_mul_of_nonneg_left hI hS
    exact hh.trans (mul_le_mul_of_nonneg_right (h1.trans hSK) (abs_nonneg t))
  · intro t
    rw [show ‖F (heisenbergY (0 : Fin 1) t)‖ = S*|t| from finiteDilationMap_y_norm _ _ hb scales t]
    exact mul_le_mul_of_nonneg_right hSY (abs_nonneg t)
  · intro t
    have hz : ∀ t : ℝ, ‖graphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hb
        (heisenbergZ 1 t)‖ ≤ (k/(α : ℝ))*Real.sqrt |t| := hZ
    have hh := finiteDilationMap_z_upper _ _ hb scales (by positivity : 0 ≤ k/(α : ℝ)) hz t
    have hc : S*(k/(α : ℝ)) ≤ K/(α : ℝ) := by
      rw [show S*(k/(α : ℝ)) = (S*k)/(α : ℝ) by ring]
      exact (div_le_div_iff_of_pos_right ha).2 hSK
    exact hh.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  · exact finiteDilationMap_z_norm_abs _ _ hb scales
  · intro t ht hmax hmin
    apply finiteDilationMap_central_net_lower (torusGraph ψ) (torusGraph_continuous ψ).measurable hb
      ha hr (by norm_num : (1 : ℝ) < 11/10) (by norm_num : (11/10 : ℝ)^2 ≤ 5/4) J (α^4) hJ
      ?_ ht hmax hmin
    intro i τ hi hlo hhi
    have he : ((α^2*ρ^(2*i) : ℕ) : ℝ) = (α : ℝ)^2*((ρ : ℝ)^2)^i := by
      push_cast
      rw [pow_mul]
    have hlo' : (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ τ := by
      rw [he,mul_one_div]
      exact hlo
    have hhi' : τ ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2 := by
      rw [he]
      exact hhi.trans_eq (by ring)
    exact hband i τ hi hlo' hhi'

#print axioms source_absolute_dilation_family

end
end RicciVerification.L1Endpoint
