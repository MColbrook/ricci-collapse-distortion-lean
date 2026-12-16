module

public import RicciVerification.L1GroupRescaling
public import RicciVerification.L1ProfileAlgebra

/-! True source group factorization and complete endpoint-profile
comparison for the actual rescaled map suppliers. The central-coordinate
error from horizontal movement is controlled by the actual group law and
actual map subadditivity; the horizontal profile is preserved in full. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace RicciVerification.L1Endpoint
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def groupHorizontalMagnitude (g : HeisenbergPoint 1) : ℝ := |g.x 0|+|g.y 0|
lemma groupHorizontalMagnitude_nonneg (g : HeisenbergPoint 1) : 0 ≤ groupHorizontalMagnitude g :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma group_axis_factorization (g : HeisenbergPoint 1) : g =
    heisenbergMul (heisenbergMul (heisenbergY (0 : Fin 1) (g.y 0))
      (heisenbergX (0 : Fin 1) (g.x 0))) (heisenbergZ 1 g.z) := by
  apply HeisenbergPoint.ext
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [heisenbergMul,heisenbergX,heisenbergY,heisenbergZ,hi]
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [heisenbergMul,heisenbergX,heisenbergY,heisenbergZ,hi]
  · simp [heisenbergMul,heisenbergX,heisenbergY,heisenbergZ]

lemma group_central_factorization (g : HeisenbergPoint 1) :
    heisenbergMul (heisenbergInv (heisenbergMul (heisenbergY (0 : Fin 1) (g.y 0))
      (heisenbergX (0 : Fin 1) (g.x 0)))) g = heisenbergZ 1 g.z := by
  have hh := congrArg (fun h => heisenbergMul
    (heisenbergInv (heisenbergMul (heisenbergY (0 : Fin 1) (g.y 0))
      (heisenbergX (0 : Fin 1) (g.x 0)))) h) (group_axis_factorization g)
  rw [←heisenbergMul_assoc,heisenbergInv_mul,heisenbergIdentity_mul] at hh
  exact hh

lemma groupMap_horizontal_bound (F : HeisenbergPoint 1 → E) {K : ℝ}
    (hmul : ∀ g h, ‖F (heisenbergMul g h)‖ ≤ ‖F g‖+‖F h‖)
    (hX : ∀ t : ℝ, ‖F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|)
    (hY : ∀ t : ℝ, ‖F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t|) (g : HeisenbergPoint 1) :
    ‖F (heisenbergMul (heisenbergY (0 : Fin 1) (g.y 0))
      (heisenbergX (0 : Fin 1) (g.x 0)))‖ ≤ K*groupHorizontalMagnitude g := by
  exact (hmul _ _).trans ((add_le_add (hY _) (hX _)).trans_eq (by unfold groupHorizontalMagnitude;ring))

lemma groupMap_profile_upper (F : HeisenbergPoint 1 → E) {K a : ℝ}
    (hmul : ∀ g h, ‖F (heisenbergMul g h)‖ ≤ ‖F g‖+‖F h‖)
    (hX : ∀ t : ℝ, ‖F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|)
    (hY : ∀ t : ℝ, ‖F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t|)
    (hZ : ∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ ≤ (K/a)*Real.sqrt |t|) (g : HeisenbergPoint 1) :
    ‖F g‖ ≤ K*(groupHorizontalMagnitude g+Real.sqrt |g.z|/a) := by
  have hh := hmul (heisenbergMul (heisenbergY (0 : Fin 1) (g.y 0))
    (heisenbergX (0 : Fin 1) (g.x 0))) (heisenbergZ 1 g.z)
  rw [←group_axis_factorization g] at hh
  exact hh.trans ((add_le_add (groupMap_horizontal_bound F hmul hX hY g) (hZ g.z)).trans_eq (by ring))

lemma groupMap_central_reverse (F : HeisenbergPoint 1 → E) {K : ℝ}
    (hmul : ∀ g h, ‖F (heisenbergMul g h)‖ ≤ ‖F g‖+‖F h‖)
    (hinv : ∀ g, ‖F (heisenbergInv g)‖ = ‖F g‖)
    (hX : ∀ t : ℝ, ‖F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|)
    (hY : ∀ t : ℝ, ‖F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t|) (g : HeisenbergPoint 1) :
    ‖F (heisenbergZ 1 g.z)‖ ≤ ‖F g‖+K*groupHorizontalMagnitude g := by
  have hh := hmul (heisenbergInv (heisenbergMul (heisenbergY (0 : Fin 1) (g.y 0))
    (heisenbergX (0 : Fin 1) (g.x 0)))) g
  rw [group_central_factorization g,hinv] at hh
  exact hh.trans ((add_le_add (groupMap_horizontal_bound F hmul hX hY g) le_rfl).trans_eq (by ring))

/-- Actual rescaled group profile over the entire finite word-ball
central range. Analytic inputs are genuine checked map estimates; the
actual source family discharges them in the final embedding assembly. -/
theorem rescaledGroupMap_finite_profile {n ρ : ℕ} (hn : 2 ≤ n) (hρ : 2 ≤ ρ)
    (F : HeisenbergPoint 1 → E) {K : ℝ} (hK : 0 ≤ K)
    (hmul : ∀ g h, ‖F (heisenbergMul g h)‖ ≤ ‖F g‖+‖F h‖)
    (hinv : ∀ g, ‖F (heisenbergInv g)‖ = ‖F g‖)
    (hX : ∀ t : ℝ, ‖F (heisenbergX (0 : Fin 1) t)‖ ≤ K*|t|)
    (hY : ∀ t : ℝ, ‖F (heisenbergY (0 : Fin 1) t)‖ ≤ K*|t|)
    (hZ : ∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ ≤ (K/(endpointAlpha n : ℝ))*Real.sqrt |t|)
    (habs : ∀ t : ℝ, ‖F (heisenbergZ 1 t)‖ = ‖F (heisenbergZ 1 |t|)‖)
    (hcentral : ∀ t : ℝ, 0 < t → (endpointAlpha n : ℝ)^2*t ≤ (2/5 : ℝ) →
      (2/5 : ℝ)/((ρ : ℝ)^2)^(endpointAlpha n^4) < (endpointAlpha n : ℝ)^2*t →
      (1/(1152*(endpointAlpha n : ℝ)))*Real.sqrt t ≤ ‖F (heisenbergZ 1 t)‖)
    (g : HeisenbergPoint 1) (hz : g.z = 0 ∨ (1 ≤ |g.z| ∧ |g.z| ≤ 4*(n : ℝ)^2)) :
    (groupHorizontalMagnitude g+Real.log (n : ℝ)^(-(1 : ℝ)/4)*Real.sqrt |g.z|)/
        (142*(1152*K+1153)) ≤
      groupHorizontalMagnitude g+‖rescaledGroupMap (endpointScale n) F g‖ ∧
    groupHorizontalMagnitude g+‖rescaledGroupMap (endpointScale n) F g‖ ≤
      (K+1)*(groupHorizontalMagnitude g+Real.log (n : ℝ)^(-(1 : ℝ)/4)*Real.sqrt |g.z|) := by
  have hσ := endpointScale_pos hn
  have ha : (0 : ℝ) < endpointAlpha n := by exact_mod_cast (show 0 < endpointAlpha n by have := endpointAlpha_ge_two n;omega)
  let G := rescaledGroupMap (endpointScale n) F
  have hmulG := rescaledGroupMap_mul_bound hσ F hmul
  have hinvG := rescaledGroupMap_inv_norm hσ F hinv
  have hXG := rescaledGroupMap_x_bound hσ F hX
  have hYG := rescaledGroupMap_y_bound hσ F hY
  have hZG := rescaledGroupMap_z_upper hσ F hZ
  have hhi := groupMap_profile_upper G hmulG hXG hYG hZG g
  have hlo : (1/1152 : ℝ)*(Real.sqrt |g.z|/(endpointAlpha n : ℝ)) ≤
      ‖G g‖+K*groupHorizontalMagnitude g := by
    rcases hz with hz | ⟨hz1,hzN⟩
    · simp only [hz,abs_zero,Real.sqrt_zero,zero_div,mul_zero]
      exact add_nonneg (norm_nonneg _) (mul_nonneg hK (groupHorizontalMagnitude_nonneg g))
    · have hh := rescaledGroupMap_finite_central_lower hn hρ F habs hcentral hz1 hzN
      have hc := groupMap_central_reverse G hmulG hinvG hXG hYG g
      have he : (1/1152 : ℝ)*(Real.sqrt |g.z|/(endpointAlpha n : ℝ)) =
          (1/(1152*(endpointAlpha n : ℝ)))*Real.sqrt |g.z| := by ring
      rw [he]
      exact hh.trans hc
  have hα := endpointAlpha_times_epsilon hn
  exact endpoint_profile_algebra (groupHorizontalMagnitude_nonneg g) (Real.sqrt_nonneg _)
    (norm_nonneg _) hK ha (Real.rpow_nonneg (by linarith [endpoint_log_nat_ge_half hn]) _) hα.1 hα.2 hlo hhi

#print axioms group_axis_factorization
#print axioms groupMap_profile_upper
#print axioms groupMap_central_reverse
#print axioms rescaledGroupMap_finite_profile

end
end RicciVerification.L1Endpoint
