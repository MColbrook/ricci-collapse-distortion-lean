module

public import RicciVerification.GrushinKernelGaugeBody
public import Mathlib.Analysis.Convex.GaugeRescale

/-! Genuine radial homeomorphisms between possibly NONCONVEX kernel bodies.
The canonical gaugeRescaleEquiv and exact gauge preservation are reused from
Mathlib Analysis.Convex.GaugeRescale, Yury Kudryashov(2023), Apache-2.0.
Those algebraic inverses do not require convexity. The canonical continuity
argument is adapted using proved kernel-gauge continuity. Boundedness and
positive contained kernel balls are explicit hypotheses, not supplied by an
unproved physical-section assertion. Quantitative metric bounds are separate. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology Bornology
open scoped Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Set E}

 theorem kernelBody_mem_nhds {ρ : ℝ} (hρ : 0<ρ) (hball : closedBall (0 : E) ρ⊆S) : S∈𝓝 (0 : E) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) (ball_subset_closedBall.trans hball)

 theorem continuous_gaugeRescale_of_gauge_continuous
    (hs : Continuous (gauge S)) (hs0 : S∈𝓝 (0 : E))
    (ht : Continuous (gauge T)) (ht0 : T∈𝓝 (0 : E)) (htb : IsVonNBounded ℝ T) :
    Continuous (gaugeRescale S T) := by
  have hta : Absorbent ℝ T := absorbent_nhds_zero ht0
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt,gaugeRescale_zero]
    nth_rewrite 2 [←comap_gauge_nhds_zero htb ht0]
    simp only [tendsto_comap_iff,Function.comp_def,gauge_gaugeRescale _ hta htb]
    exact tendsto_gauge_nhds_zero hs0
  · exact (hs.continuousAt.div ht.continuousAt ((gauge_pos hta htb).mpr hx).ne').smul continuousAt_id

 def kernelGaugeRescaleHomeomorph {ρ σ : NNReal} (hρ : 0<ρ) (hσ : 0<σ)
    (hsball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hsstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) (hsb : IsVonNBounded ℝ S)
    (htball : closedBall (0 : E) (σ : ℝ)⊆T)
    (htstar : ∀p∈closedBall (0 : E) (σ : ℝ),StarConvex ℝ p T) (htb : IsVonNBounded ℝ T) : E≃ₜE where
  toEquiv := gaugeRescaleEquiv S T
    (absorbent_nhds_zero (kernelBody_mem_nhds (show (0 : ℝ)<ρ from hρ) hsball)) hsb
    (absorbent_nhds_zero (kernelBody_mem_nhds (show (0 : ℝ)<σ from hσ) htball)) htb
  continuous_toFun := continuous_gaugeRescale_of_gauge_continuous
    (kernelGauge_lipschitz hρ hsball hsstar).continuous (kernelBody_mem_nhds hρ hsball)
    (kernelGauge_lipschitz hσ htball htstar).continuous (kernelBody_mem_nhds hσ htball) htb
  continuous_invFun := continuous_gaugeRescale_of_gauge_continuous
    (kernelGauge_lipschitz hσ htball htstar).continuous (kernelBody_mem_nhds hσ htball)
    (kernelGauge_lipschitz hρ hsball hsstar).continuous (kernelBody_mem_nhds hρ hsball) hsb

 theorem kernelGaugeRescaleHomeomorph_apply {ρ σ : NNReal} (hρ : 0<ρ) (hσ : 0<σ)
    (hsball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hsstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) (hsb : IsVonNBounded ℝ S)
    (htball : closedBall (0 : E) (σ : ℝ)⊆T)
    (htstar : ∀p∈closedBall (0 : E) (σ : ℝ),StarConvex ℝ p T) (htb : IsVonNBounded ℝ T) (x : E) :
    kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb x=gaugeRescale S T x := rfl

 theorem kernelGaugeRescaleHomeomorph_gauge {ρ σ : NNReal} (hρ : 0<ρ) (hσ : 0<σ)
    (hsball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hsstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) (hsb : IsVonNBounded ℝ S)
    (htball : closedBall (0 : E) (σ : ℝ)⊆T)
    (htstar : ∀p∈closedBall (0 : E) (σ : ℝ),StarConvex ℝ p T) (htb : IsVonNBounded ℝ T) (x : E) :
    gauge T (kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb x)=gauge S x :=
  gauge_gaugeRescale S (absorbent_nhds_zero (kernelBody_mem_nhds hσ htball)) htb x

 theorem kernelGaugeRescaleHomeomorph_image_body {ρ σ : NNReal} (hρ : 0<ρ) (hσ : 0<σ)
    (hsball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hsstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) (hsb : IsVonNBounded ℝ S)
    (htball : closedBall (0 : E) (σ : ℝ)⊆T)
    (htstar : ∀p∈closedBall (0 : E) (σ : ℝ),StarConvex ℝ p T) (htb : IsVonNBounded ℝ T)
    (hsclosed : IsClosed S) (htclosed : IsClosed T) :
    kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb '' S=T := by
  let H := kernelGaugeRescaleHomeomorph hρ hσ hsball hsstar hsb htball htstar htb
  have hg (x : E) : gauge T (H x)=gauge S x :=
    kernelGaugeRescaleHomeomorph_gauge hρ hσ hsball hsstar hsb htball htstar htb x
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    apply (kernelGauge_le_one_iff_mem (show (0 : ℝ)<σ from hσ) htball htstar htclosed).mp
    rw [hg]
    exact gauge_le_one_of_mem hx
  · intro y hy
    refine ⟨H.symm y,?_,H.apply_symm_apply y⟩
    apply (kernelGauge_le_one_iff_mem (show (0 : ℝ)<ρ from hρ) hsball hsstar hsclosed).mp
    rw [←hg,H.apply_symm_apply]
    exact gauge_le_one_of_mem hy

 theorem kernelGauge_norm_lower {ρ R : ℝ} (hρ : 0<ρ)
    (hball : closedBall (0 : E) ρ⊆S) (hR : 0≤R) (houter : S⊆closedBall (0 : E) R) (x : E) :
    ‖x‖/R≤gauge S x := by
  exact le_gauge_of_subset_closedBall
    ((absorbent_ball_zero hρ).mono (ball_subset_closedBall.trans hball)) hR houter

 theorem kernelGauge_positive {ρ R : ℝ} (hρ : 0<ρ)
    (hball : closedBall (0 : E) ρ⊆S) (hR : 0<R) (houter : S⊆closedBall (0 : E) R)
    {x : E} (hx : x≠0) : 0<gauge S x := by
  exact (div_pos (norm_pos_iff.mpr hx) hR).trans_le (kernelGauge_norm_lower hρ hball hR.le houter x)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.kernelBody_mem_nhds
#print axioms RicciVerification.Grushin.Wu.continuous_gaugeRescale_of_gauge_continuous
#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescaleHomeomorph
#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescaleHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescaleHomeomorph_gauge
#print axioms RicciVerification.Grushin.Wu.kernelGaugeRescaleHomeomorph_image_body
#print axioms RicciVerification.Grushin.Wu.kernelGauge_norm_lower
#print axioms RicciVerification.Grushin.Wu.kernelGauge_positive
