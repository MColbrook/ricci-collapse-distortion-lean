module

public import RicciVerification.GrushinRoundPairBoundaryChildren

/-! Scalar upper estimates for a chain of three source legs. Each leg
is at most the direct source distance. The radial weights are allowed
to vanish, with literal zero-distance compatibility specified explicitly.
All arithmetic is exact and proved in the Lean kernel. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem weighted_leg_upper_global (K r e R d W D : ℝ)
    (hK : 0≤K) (hr : 0≤r) (he : 0≤e) (hd : 0≤d) (hR : 0≤R)
    (hdW : d≤W) (hde : d≤e) (hrW : r≤W+e) (hRr : R≤2*r+2*e)
    (hu : W*D^2≤K*d^2) (hz : d=0 → D=0) : R*D^2≤6*K*e^2 := by
  have hW : 0≤W := hd.trans hdW
  have hde2 := pow_le_pow_left₀ hd hde 2
  by_cases hre : 2*e≤r
  · have hRW : R≤6*W := by linarith only [hrW,hRr,hre]
    have hm := mul_le_mul_of_nonneg_right hRW (sq_nonneg D)
    have hsq := mul_le_mul_of_nonneg_left hde2 hK
    nlinarith only [hm,hu,hsq]
  · have hRe : R≤6*e := by linarith only [hRr,le_of_lt (lt_of_not_ge hre)]
    have hD : D^2≤K*d := by
      by_cases hdz : d=0
      · rw [hz hdz,hdz]
        simp only [zero_pow (by decide : 2≠0),mul_zero,le_refl]
      · have hdp : 0<d := lt_of_le_of_ne hd (Ne.symm hdz)
        apply (mul_le_mul_iff_right₀ hdp).mp
        have hm := mul_le_mul_of_nonneg_right hdW (sq_nonneg D)
        nlinarith only [hu,hm]
    have hKd := mul_le_mul_of_nonneg_left hde hK
    have hm := mul_le_mul_of_nonneg_left (hD.trans hKd) hR
    have hp := mul_le_mul_of_nonneg_right hRe (mul_nonneg hK he)
    nlinarith only [hm,hp]

 theorem weighted_chain_three_upper_sq (K R e D₁ D₂ D₃ E : ℝ)
    (hR : 0≤R) (hE : 0≤E) (hD : 0≤D₁+D₂+D₃) (htri : E≤D₁+D₂+D₃)
    (h₁ : R*D₁^2≤6*K*e^2) (h₂ : R*D₂^2≤6*K*e^2)
    (h₃ : R*D₃^2≤6*K*e^2) : R*E^2≤54*K*e^2 := by
  have hsq := (sq_le_sq₀ hE hD).2 htri
  have hsum : (D₁+D₂+D₃)^2≤3*(D₁^2+D₂^2+D₃^2) := by
    nlinarith only [sq_nonneg (D₁-D₂),sq_nonneg (D₁-D₃),sq_nonneg (D₂-D₃)]
  have hm := mul_le_mul_of_nonneg_left (hsq.trans hsum) hR
  nlinarith only [hm,h₁,h₂,h₃]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.weighted_leg_upper_global
#print axioms RicciVerification.Grushin.Wu.weighted_chain_three_upper_sq
