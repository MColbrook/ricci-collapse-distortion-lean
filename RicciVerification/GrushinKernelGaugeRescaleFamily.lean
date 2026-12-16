module

public import RicciVerification.GrushinRadialRatioFamilyBounds
public import RicciVerification.GrushinKernelGaugeRescaleBounds
public import RicciVerification.GrushinKernelGaugeFamily

/-! Quantitative joint bounds for actual canonical radial gauge rescaling
between moving, possibly nonconvex kernel bodies. All point-matching,
kernel balls and outer radii are explicit. The parameter term retains
norm(y); no uniform estimate on an unbounded product is asserted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Z]

 theorem kernelGaugeRescale_family_joint (S T : Z→Set E) {ρ σ R K L : ℝ}
    (hρ : 0<ρ) (hσ : 0<σ) (hR : 0<R) (hK : 0≤K) (hL : 0≤L)
    (hsball : ∀z,closedBall (0 : E) ρ⊆S z)
    (hsstar : ∀z,∀p∈closedBall (0 : E) ρ,StarConvex ℝ p (S z))
    (htball : ∀z,closedBall (0 : E) σ⊆T z)
    (htstar : ∀z,∀p∈closedBall (0 : E) σ,StarConvex ℝ p (T z))
    (htouter : ∀z,T z⊆closedBall (0 : E) R)
    (hsmove : ∀z w,∀u∈S z,∃v∈S w,‖u-v‖≤K*dist z w)
    (htmove : ∀z w,∀u∈T z,∃v∈T w,‖u-v‖≤L*dist z w)
    (z w : Z) (x y : E) :
    ‖gaugeRescale (S z) (T z) x-gaugeRescale (S w) (T w) y‖≤
      (2*(R/ρ)+(R/ρ)*(R/σ))*‖x-y‖+
      (R*K/(ρ ^ 2)+(R ^ 2)*L/(ρ*(σ ^ 2)))*dist z w*‖y‖ := by
  have hlow (a : Z) (p : E) : (1/R)*‖p‖≤gauge (T a) p := by
    simpa only [div_eq_inv_mul,one_div,mul_one] using
      kernelGauge_norm_lower hσ (htball a) hR.le (htouter a) p
  have hsm (a b : Z) (p : E) :
      |gauge (S a) p-gauge (S b) p|≤(K/(ρ ^ 2))*dist a b*‖p‖ := by
    have h := kernelGauge_family_difference S hρ hK hsball hsstar hsmove a b p
    convert h using 1 <;> field_simp [hρ.ne'] <;> ring
  have htm (a b : Z) (p : E) :
      |gauge (T a) p-gauge (T b) p|≤(L/(σ ^ 2))*dist a b*‖p‖ := by
    have h := kernelGauge_family_difference T hσ hL htball htstar htmove a b p
    convert h using 1 <;> field_simp [hσ.ne'] <;> ring
  have h := radialRatioRescale_joint_difference (fun a => gauge (S a)) (fun a => gauge (T a))
    (U:=1/ρ) (V:=1/σ) (l:=1/R) (P:=K/(ρ ^ 2)) (Q:=L/(σ ^ 2))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun _ => gauge_zero) hlow
    (fun a p q => kernelGauge_abs_difference hρ (hsball a) (hsstar a) p q)
    (fun a p q => kernelGauge_abs_difference hσ (htball a) (htstar a) p q) hsm htm z w x y
  have hspace : 2*((1/ρ)/(1/R))+((1/ρ)/(1/R))*((1/σ)/(1/R))=
      2*(R/ρ)+(R/ρ)*(R/σ) := by field_simp [hρ.ne',hσ.ne',hR.ne'] <;> ring
  have hparameter : (K/(ρ ^ 2))/(1/R)+((1/ρ)/(1/R))*((L/(σ ^ 2))/(1/R))=
      R*K/(ρ ^ 2)+(R ^ 2)*L/(ρ*(σ ^ 2)) := by field_simp [hρ.ne',hσ.ne',hR.ne'] <;> ring
  rw [hspace,hparameter] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescale_family_joint
