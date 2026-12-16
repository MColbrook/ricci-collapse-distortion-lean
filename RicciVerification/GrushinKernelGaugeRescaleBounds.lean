module

public import RicciVerification.GrushinRadialRatioBounds

/-! True global metric bounds for canonical gauge rescaling between
possibly NONCONVEX kernel bodies. All kernel balls and outer radii are
explicit. The existing actual gauge-rescale homeomorphism supplies its
inverse; no global convexity or metric inverse premise is assumed. The
bilateral constant is chosen once before all pairs, not as distortion. -/
@[expose] public section
noncomputable section
open Set Metric Bornology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Set E}

 theorem kernelGauge_abs_difference {ρ : ℝ} (hρ : 0<ρ)
    (hball : closedBall (0 : E) ρ⊆S)
    (hstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S) (x y : E) :
    |gauge S x-gauge S y|≤(1/ρ)*‖x-y‖ := by
  have hxy := kernelGauge_le_add_norm hρ hball hstar x y
  have hyx := kernelGauge_le_add_norm hρ hball hstar y x
  rw [norm_sub_rev y x] at hyx
  have h : |gauge S x-gauge S y|≤‖x-y‖/ρ := abs_le.mpr ⟨by linarith only [hyx],by linarith only [hxy]⟩
  simpa only [div_eq_inv_mul,one_div,mul_one] using h

 theorem kernelGaugeRescale_dist_bound {ρ σ R : ℝ} (hρ : 0<ρ) (hσ : 0<σ) (hR : 0<R)
    (hsball : closedBall (0 : E) ρ⊆S)
    (hsstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S)
    (htball : closedBall (0 : E) σ⊆T)
    (htstar : ∀p∈closedBall (0 : E) σ,StarConvex ℝ p T)
    (htouter : T⊆closedBall (0 : E) R) (x y : E) :
    dist (gaugeRescale S T x) (gaugeRescale S T y)≤
      (2*(R/ρ)+(R/ρ)*(R/σ))*dist x y := by
  have hlow (p : E) : (1/R)*‖p‖≤gauge T p := by
    have h := kernelGauge_norm_lower hσ htball hR.le htouter p
    simpa only [div_eq_inv_mul,one_div,mul_one] using h
  have h := radialRatioRescale_difference (gauge S) (gauge T) (U:=1/ρ) (V:=1/σ) (l:=1/R)
    (by positivity) (by positivity) (by positivity) (by simp) hlow
    (fun p q => kernelGauge_abs_difference hρ hsball hsstar p q)
    (fun p q => kernelGauge_abs_difference hσ htball htstar p q) x y
  have h1 : (1/ρ)/(1/R)=R/ρ := by field_simp [hρ.ne',hR.ne'] <;> ring
  have h2 : (1/σ)/(1/R)=R/σ := by field_simp [hσ.ne',hR.ne'] <;> ring
  rw [h1,h2] at h
  simpa only [radialRatioRescale,gaugeRescale,dist_eq_norm] using h

 theorem kernelGaugeRescaleHomeomorph_bilateral {ρ σ : NNReal} (hρ : 0<ρ) (hσ : 0<σ)
    (hsball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hsstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) (hsb : IsVonNBounded ℝ S)
    (htball : closedBall (0 : E) (σ : ℝ)⊆T)
    (htstar : ∀p∈closedBall (0 : E) (σ : ℝ),StarConvex ℝ p T) (htb : IsVonNBounded ℝ T)
    {R Q : ℝ} (hR : 0<R) (hQ : 0<Q)
    (hsouter : S⊆closedBall (0 : E) R) (htouter : T⊆closedBall (0 : E) Q) :
    ∃C : ℝ,1≤C ∧ ∀x y : E,
      dist (kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb x)
        (kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb y)≤C*dist x y ∧
      dist x y≤C*dist (kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb x)
        (kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb y) := by
  let H := kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb
  let U : ℝ := 2*(Q/(ρ : ℝ))+(Q/(ρ : ℝ))*(Q/(σ : ℝ))
  let V : ℝ := 2*(R/(σ : ℝ))+(R/(σ : ℝ))*(R/(ρ : ℝ))
  let C := max 1 (max U V)
  have hU : U≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hV : V≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro x y
  have hf := kernelGaugeRescale_dist_bound (show (0 : ℝ)<ρ from hρ) (show (0 : ℝ)<σ from hσ)
    hQ hsball hsstar htball htstar htouter x y
  change dist (H x) (H y)≤U*dist x y at hf
  have hb := kernelGaugeRescale_dist_bound (show (0 : ℝ)<σ from hσ) (show (0 : ℝ)<ρ from hρ)
    hR htball htstar hsball hsstar hsouter (H x) (H y)
  change dist (H.symm (H x)) (H.symm (H y))≤V*dist (H x) (H y) at hb
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hb
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right hU dist_nonneg),
    hb.trans (mul_le_mul_of_nonneg_right hV dist_nonneg)⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.kernelGauge_abs_difference
#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescale_dist_bound
#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescaleHomeomorph_bilateral
