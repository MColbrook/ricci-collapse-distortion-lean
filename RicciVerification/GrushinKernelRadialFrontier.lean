module

public import RicciVerification.GrushinKernelGaugeRescaleBounds
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Normed.Module.Convex

/-! A genuine sphere-to-frontier homeomorphism for a closed, bounded body
with a positive ball of star centers. Canonical gauge rescaling supplies
the ambient inverse. The source sphere uses the true Euclidean norm in
applications. The inverse on the frontier is explicit radial normalization.
No convexity of the target or assumed boundary parametrization is used. -/
@[expose] public section
noncomputable section
open Set Metric Bornology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

 theorem unitClosedBall_star (p : E) (hp : p∈closedBall (0 : E) 1) :
    StarConvex ℝ p (closedBall (0 : E) 1) := (convex_closedBall (0 : E) 1).starConvex hp

 def kernelRadialAmbientHomeomorph {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hb : IsVonNBounded ℝ S) : E≃ₜE :=
    kernelGaugeRescaleHomeomorph (ρ:=1) (σ:=ρ) (by norm_num) hρ
      (Subset.refl _) unitClosedBall_star (NormedSpace.isVonNBounded_closedBall ℝ E 1)
      hball hstar hb

 theorem kernelRadialAmbientHomeomorph_apply {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hb : IsVonNBounded ℝ S) (x : E) :
    kernelRadialAmbientHomeomorph hρ hball hstar hb x=(‖x‖/gauge S x) • x := by
  change gaugeRescale (closedBall (0 : E) 1) S x=_
  rw [gaugeRescale,gauge_closedBall (by norm_num : (0 : ℝ)≤1),div_one]

 theorem kernelRadialAmbientHomeomorph_frontier_iff {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hb : IsVonNBounded ℝ S) (hc : IsClosed S) (x : E) :
    x∈sphere (0 : E) 1 ↔ kernelRadialAmbientHomeomorph hρ hball hstar hb x∈frontier S := by
  rw [←kernelGauge_eq_one_iff_mem_frontier hρ hball hstar hc]
  change x∈sphere (0 : E) 1 ↔
    gauge S (kernelGaugeRescaleHomeomorph (ρ:=1) (σ:=ρ) (by norm_num) hρ
      (Subset.refl _) unitClosedBall_star (NormedSpace.isVonNBounded_closedBall ℝ E 1)
      hball hstar hb x)=1
  rw [kernelGaugeRescaleHomeomorph_gauge]
  change x∈sphere (0 : E) 1 ↔ gauge (closedBall (0 : E) 1) x=1
  rw [gauge_closedBall (by norm_num : (0 : ℝ)≤1),div_one]
  simp only [mem_sphere,dist_zero_right]

 def kernelRadialSphereHomeomorph {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hb : IsVonNBounded ℝ S) (hc : IsClosed S) : sphere (0 : E) 1≃ₜfrontier S :=
    (kernelRadialAmbientHomeomorph hρ hball hstar hb).subtype
      (kernelRadialAmbientHomeomorph_frontier_iff hρ hball hstar hb hc)

 theorem kernelRadialSphereHomeomorph_apply {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hb : IsVonNBounded ℝ S) (hc : IsClosed S) (x : sphere (0 : E) 1) :
    (kernelRadialSphereHomeomorph hρ hball hstar hb hc x : E)=(1/gauge S (x : E)) • (x : E) := by
  change kernelRadialAmbientHomeomorph hρ hball hstar hb (x : E)=_
  rw [kernelRadialAmbientHomeomorph_apply]
  have hx : ‖(x : E)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  rw [hx]

 theorem kernelRadialSphereHomeomorph_symm_apply {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hb : IsVonNBounded ℝ S) (hc : IsClosed S) (x : frontier S) :
    ((kernelRadialSphereHomeomorph hρ hball hstar hb hc).symm x : E)=
      (1/‖(x : E)‖) • (x : E) := by
  change gaugeRescale S (closedBall (0 : E) 1) (x : E)=_
  rw [gaugeRescale,gauge_closedBall (by norm_num : (0 : ℝ)≤1),div_one,
    (kernelGauge_eq_one_iff_mem_frontier hρ hball hstar hc).mpr x.property]

 theorem kernelFrontier_norm_lower {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S)
    (hc : IsClosed S) {x : E} (hx : x∈frontier S) : (ρ : ℝ)≤‖x‖ := by
  have h := kernelGauge_norm_upper (show (0 : ℝ)<ρ from hρ) hball hstar x
  rw [(kernelGauge_eq_one_iff_mem_frontier hρ hball hstar hc).mpr hx] at h
  have hh := (le_div_iff₀ (show (0 : ℝ)<ρ from hρ)).mp h
  simpa only [one_mul] using hh

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unitClosedBall_star
#print axioms RicciVerification.Grushin.Wu.kernelRadialAmbientHomeomorph
#print axioms RicciVerification.Grushin.Wu.kernelRadialAmbientHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.kernelRadialAmbientHomeomorph_frontier_iff
#print axioms RicciVerification.Grushin.Wu.kernelRadialSphereHomeomorph
#print axioms RicciVerification.Grushin.Wu.kernelRadialSphereHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.kernelRadialSphereHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.kernelFrontier_norm_lower
