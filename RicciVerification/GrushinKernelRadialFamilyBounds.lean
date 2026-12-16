module

public import RicciVerification.GrushinKernelGaugeRescaleFamily
public import RicciVerification.GrushinKernelRadialFrontier

/-! Quantitative joint bounds for radial sphere/body parametrizations.
The common kernel, actual matching witnesses and forward outer bound are
explicit. The unit sphere uses the declared norm, hence true Euclidean
norm in applications. Norm(y) is retained off the unit sphere. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Z]

 theorem kernelRadial_family_joint (B : Z→Set E) {ρ R K : ℝ}
    (hρ : 0<ρ) (hR : 0<R) (hK : 0≤K)
    (hball : ∀z,closedBall (0 : E) ρ⊆B z)
    (hstar : ∀z,∀p∈closedBall (0 : E) ρ,StarConvex ℝ p (B z))
    (houter : ∀z,B z⊆closedBall (0 : E) R)
    (hmove : ∀z w,∀u∈B z,∃v∈B w,‖u-v‖≤K*dist z w)
    (z w : Z) (x y : E) :
    ‖gaugeRescale (closedBall (0 : E) 1) (B z) x-
      gaugeRescale (closedBall (0 : E) 1) (B w) y‖≤
      (2*R+(R ^ 2)/ρ)*‖x-y‖+((R ^ 2)*K/(ρ ^ 2))*dist z w*‖y‖ := by
  have h := kernelGaugeRescale_family_joint (fun _ : Z => closedBall (0 : E) 1) B
    (ρ:=1) (σ:=ρ) (R:=R) (K:=0) (L:=K) (by norm_num) hρ hR (by norm_num) hK
    (fun _ => Subset.refl _) (fun _ => unitClosedBall_star) hball hstar houter
    (fun _ _ u hu => ⟨u,hu,by simp⟩) hmove z w x y
  have h0 : 2*(R/1)+(R/1)*(R/ρ)=2*R+(R ^ 2)/ρ := by ring
  have h1 : R*0/(1 ^ 2)+(R ^ 2)*K/(1*(ρ ^ 2))=(R ^ 2)*K/(ρ ^ 2) := by ring
  rw [h0,h1] at h
  exact h

 theorem kernelRadialSphere_family_joint (B : Z→Set E) {ρ R K : ℝ}
    (hρ : 0<ρ) (hR : 0<R) (hK : 0≤K)
    (hball : ∀z,closedBall (0 : E) ρ⊆B z)
    (hstar : ∀z,∀p∈closedBall (0 : E) ρ,StarConvex ℝ p (B z))
    (houter : ∀z,B z⊆closedBall (0 : E) R)
    (hmove : ∀z w,∀u∈B z,∃v∈B w,‖u-v‖≤K*dist z w)
    (z w : Z) (x y : sphere (0 : E) 1) :
    ‖(1/gauge (B z) (x : E)) • (x : E)-(1/gauge (B w) (y : E)) • (y : E)‖≤
      (2*R+(R ^ 2)/ρ)*dist x y+((R ^ 2)*K/(ρ ^ 2))*dist z w := by
  have h := kernelRadial_family_joint B hρ hR hK hball hstar houter hmove z w (x : E) (y : E)
  have hx : ‖(x : E)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hy : ‖(y : E)‖=1 := by simpa only [mem_sphere,dist_zero_right] using y.property
  rw [gaugeRescale,gaugeRescale,gauge_closedBall (by norm_num : (0 : ℝ)≤1),
    gauge_closedBall (by norm_num : (0 : ℝ)≤1),div_one,div_one,hx,hy,mul_one] at h
  change ‖(1/gauge (B z) (x : E)) • (x : E)-(1/gauge (B w) (y : E)) • (y : E)‖≤
    (2*R+(R ^ 2)/ρ)*dist (x : E) (y : E)+((R ^ 2)*K/(ρ ^ 2))*dist z w
  simpa only [dist_eq_norm] using h

 theorem kernelRadialInverse_family_joint (B : Z→Set E) {ρ K : ℝ}
    (hρ : 0<ρ) (hK : 0≤K)
    (hball : ∀z,closedBall (0 : E) ρ⊆B z)
    (hstar : ∀z,∀p∈closedBall (0 : E) ρ,StarConvex ℝ p (B z))
    (hmove : ∀z w,∀u∈B z,∃v∈B w,‖u-v‖≤K*dist z w)
    (z w : Z) (x y : E) :
    ‖gaugeRescale (B z) (closedBall (0 : E) 1) x-
      gaugeRescale (B w) (closedBall (0 : E) 1) y‖≤
      (3/ρ)*‖x-y‖+(K/(ρ ^ 2))*dist z w*‖y‖ := by
  have h := kernelGaugeRescale_family_joint B (fun _ : Z => closedBall (0 : E) 1)
    (ρ:=ρ) (σ:=1) (R:=1) (K:=K) (L:=0) hρ (by norm_num) (by norm_num) hK (by norm_num)
    hball hstar (fun _ => Subset.refl _) (fun _ => unitClosedBall_star) (fun _ => Subset.refl _)
    hmove (fun _ _ u hu => ⟨u,hu,by simp⟩) z w x y
  have h0 : 2*(1/ρ)+(1/ρ)*(1/1)=3/ρ := by ring
  have h1 : 1*K/(ρ ^ 2)+(1 ^ 2)*0/(ρ*(1 ^ 2))=K/(ρ ^ 2) := by ring
  rw [h0,h1] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.kernelRadial_family_joint
#print axioms RicciVerification.Grushin.Wu.kernelRadialSphere_family_joint
#print axioms RicciVerification.Grushin.Wu.kernelRadialInverse_family_joint
