module

public import RicciVerification.L1DilationBounds
public import RicciVerification.L1FiniteRescaling

/-! True rescaling of actual source group maps. Source dilations preserve
the actual law, and positive scalar normalization preserves actual norm
invariance and axis bounds. The concrete finite scale covers every
possible nonzero central magnitude in [1,4n²]. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace RicciVerification.L1Endpoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rescaledGroupMap (σ : ℝ) (F : HeisenbergPoint 1 → E) (g : HeisenbergPoint 1) : E :=
  (1/σ) • F (heisenbergDilation σ g)

lemma rescaledGroupMap_norm {σ : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E) (g : HeisenbergPoint 1) :
    ‖rescaledGroupMap σ F g‖ = (1/σ)*‖F (heisenbergDilation σ g)‖ := by
  rw [rescaledGroupMap,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hσ)]

lemma rescaledGroupMap_relative {σ : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E)
    (hrel : ∀ g h, ‖F h-F g‖ = ‖F (heisenbergMul (heisenbergInv g) h)‖) (g h : HeisenbergPoint 1) :
    ‖rescaledGroupMap σ F h-rescaledGroupMap σ F g‖ =
      ‖rescaledGroupMap σ F (heisenbergMul (heisenbergInv g) h)‖ := by
  change ‖(1/σ) • F (heisenbergDilation σ h)-(1/σ) • F (heisenbergDilation σ g)‖ = _
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hσ),hrel,
    rescaledGroupMap_norm hσ,heisenbergDilation_mul,heisenbergDilation_inv_eq]

lemma rescaledGroupMap_mul_bound {σ : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E)
    (hmul : ∀ g h, ‖F (heisenbergMul g h)‖ ≤ ‖F g‖+‖F h‖) (g h : HeisenbergPoint 1) :
    ‖rescaledGroupMap σ F (heisenbergMul g h)‖ ≤
      ‖rescaledGroupMap σ F g‖+‖rescaledGroupMap σ F h‖ := by
  rw [rescaledGroupMap_norm hσ,rescaledGroupMap_norm hσ,rescaledGroupMap_norm hσ,
    heisenbergDilation_mul,←mul_add]
  exact mul_le_mul_of_nonneg_left (hmul _ _) (one_div_nonneg.mpr hσ.le)

lemma rescaledGroupMap_inv_norm {σ : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E)
    (hinv : ∀ g, ‖F (heisenbergInv g)‖ = ‖F g‖) (g : HeisenbergPoint 1) :
    ‖rescaledGroupMap σ F (heisenbergInv g)‖ = ‖rescaledGroupMap σ F g‖ := by
  rw [rescaledGroupMap_norm hσ,rescaledGroupMap_norm hσ,heisenbergDilation_inv_eq,hinv]

lemma rescaledGroupMap_x_bound {σ K : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E)
    (hX : ∀ t : ℝ, ‖F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|) (t : ℝ) :
    ‖rescaledGroupMap σ F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t| := by
  rw [rescaledGroupMap_norm hσ,heisenbergDilation_x]
  have hh := mul_le_mul_of_nonneg_left (hX (σ*t)) (one_div_nonneg.mpr hσ.le)
  exact hh.trans_eq (by rw [abs_mul,abs_of_pos hσ];field_simp [hσ.ne'] <;> ring)

lemma rescaledGroupMap_y_bound {σ K : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E)
    (hY : ∀ t : ℝ, ‖F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t|) (t : ℝ) :
    ‖rescaledGroupMap σ F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t| := by
  rw [rescaledGroupMap_norm hσ,heisenbergDilation_y]
  have hh := mul_le_mul_of_nonneg_left (hY (σ*t)) (one_div_nonneg.mpr hσ.le)
  exact hh.trans_eq (by rw [abs_mul,abs_of_pos hσ];field_simp [hσ.ne'] <;> ring)

lemma rescaledGroupMap_z_upper {σ K a : ℝ} (hσ : 0 < σ) (F : HeisenbergPoint 1 → E)
    (hZ : ∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ ≤ (K/a)*Real.sqrt |t|) (t : ℝ) :
    ‖rescaledGroupMap σ F (heisenbergZ 1 t)‖ ≤ (K/a)*Real.sqrt |t| := by
  rw [rescaledGroupMap_norm hσ,heisenbergDilation_z]
  have hh := mul_le_mul_of_nonneg_left (hZ (σ^2*t)) (one_div_nonneg.mpr hσ.le)
  exact hh.trans_eq (by rw [sqrt_abs_scale_sq,abs_of_pos hσ];field_simp [hσ.ne'] <;> ring)

/-- Genuine finite central lower bound, for both signs, after the actual
source rescaling. Every coverage condition follows from the actual n,
alpha and sigma; none is assumed for the finite configuration. -/
theorem rescaledGroupMap_finite_central_lower {n ρ : ℕ} (hn : 2 ≤ n) (hρ : 2 ≤ ρ)
    (F : HeisenbergPoint 1 → E)
    (habs : ∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ = ‖F (heisenbergZ 1 |t|)‖)
    (hZ : ∀ t : ℝ, 0 < t → (endpointAlpha n : ℝ)^2*t ≤ (2/5 : ℝ) →
      (2/5 : ℝ)/((ρ : ℝ)^2)^(endpointAlpha n^4) < (endpointAlpha n : ℝ)^2*t →
      (1/(1152*(endpointAlpha n : ℝ)))*Real.sqrt t ≤ ‖F (heisenbergZ 1 t)‖)
    {z : ℝ} (hz1 : 1 ≤ |z|) (hzN : |z| ≤ 4*(n : ℝ)^2) :
    (1/(1152*(endpointAlpha n : ℝ)))*Real.sqrt |z| ≤
      ‖rescaledGroupMap (endpointScale n) F (heisenbergZ 1 z)‖ := by
  have hσ := endpointScale_pos hn
  have ha : (0 : ℝ) < endpointAlpha n := by exact_mod_cast (show 0 < endpointAlpha n by have := endpointAlpha_ge_two n;omega)
  have hc := endpointScale_covers_central_range hn hρ hz1 hzN
  have hb := hZ (endpointScale n^2*|z|) hc.1 hc.2.1 hc.2.2
  rw [rescaledGroupMap_norm hσ,heisenbergDilation_z,habs,
    abs_mul,abs_of_nonneg (sq_nonneg (endpointScale n))]
  have hm := mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr hσ.le)
  have hs : Real.sqrt (endpointScale n^2*|z|) = endpointScale n*Real.sqrt |z| := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hσ]
  rw [hs] at hm
  have he : (1/(endpointScale n))*((1/(1152*(endpointAlpha n : ℝ)))*
      (endpointScale n*Real.sqrt |z|)) = (1/(1152*(endpointAlpha n : ℝ)))*Real.sqrt |z| := by
    field_simp [ha.ne',hσ.ne'] <;> ring
  rwa [he] at hm

#print axioms rescaledGroupMap_relative
#print axioms rescaledGroupMap_mul_bound
#print axioms rescaledGroupMap_x_bound
#print axioms rescaledGroupMap_z_upper
#print axioms rescaledGroupMap_finite_central_lower

end
end RicciVerification.L1Endpoint
