module

public import RicciVerification.L1IntrinsicFlow
public import TauCeti.Analysis.ODE.InitialCondition

/-! Smoothness and actual displacement estimates for the characteristic
charts used in the Naor--Young constructive L1 endpoint. Reuse:
TauCeti.Analysis.ODE.InitialCondition (Apache-2.0), which proves smooth
parameter dependence of the same Picard flow, not of an auxiliary flow.
No bound for a specially constructed oscillating graph is asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicFlow_snd_hasDerivAt (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun r => (intrinsicFlow ψ hψ q r).2)
      (-ψ (intrinsicFlow ψ hψ q s)) s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (intrinsicFlow_hasDerivAt ψ hψ q s)

/-- Actual vertical drift bound for the characteristic flow of a graph
with a proved height bound. It holds for both signs of time. -/
theorem intrinsicFlow_vertical_drift (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {B : ℝ} (hB : ∀ q, |ψ q| ≤ B)
    (q : ℝ × ℝ) (s : ℝ) :
    |(intrinsicFlow ψ hψ q s).2-q.2| ≤ B*|s| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun r => (intrinsicFlow ψ hψ q r).2)
    (f' := fun r => -ψ (intrinsicFlow ψ hψ q r))
    (fun r _ => (intrinsicFlow_snd_hasDerivAt ψ hψ q r).hasDerivWithinAt)
    (fun r _ => by simpa only [Real.norm_eq_abs,abs_neg] using hB (intrinsicFlow ψ hψ q r))
    convex_univ (mem_univ 0) (mem_univ s)
  simpa only [intrinsicFlow_zero,Real.norm_eq_abs,sub_zero] using hh

/-- The actual global characteristic flow is as smooth as the input
field, jointly in both its initial coordinates and its time. -/
theorem intrinsicFlow_contDiff (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {n : ℕ∞} (hSmooth : ContDiff ℝ (n+1) ψ) :
    ContDiff ℝ (n+1) (fun p : (ℝ × ℝ) × ℝ => intrinsicFlow ψ hψ p.1 p.2) := by
  apply ODE.contDiff_globalSolution (intrinsicField ψ) (intrinsicField_lipschitz hψ)
  change ContDiff ℝ (n+1) (fun q : ℝ × ℝ => ((1 : ℝ),-ψ q))
  simpa only [Pi.neg_def] using contDiff_const.prodMk hSmooth.neg

/-- Smoothness of the genuine chart, of any positive finite or infinite
regularity order carried by the input field. -/
theorem intrinsicChart_contDiff (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {n : ℕ∞} (hSmooth : ContDiff ℝ (n+1) ψ)
    (q : ℝ × ℝ) : ContDiff ℝ (n+1) (intrinsicChart ψ hψ q) :=
  (intrinsicFlow_contDiff ψ hψ hSmooth).comp
    ((contDiff_const.prodMk (contDiff_const.add contDiff_snd)).prodMk contDiff_fst)

/-- Smoothness of the actual inverse chart defined by backwards flow. -/
theorem intrinsicChart_symm_contDiff (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {n : ℕ∞} (hSmooth : ContDiff ℝ (n+1) ψ)
    (q : ℝ × ℝ) :
    ContDiff ℝ (n+1) (intrinsicChartHomeomorph ψ hψ q).symm := by
  exact (contDiff_fst.sub contDiff_const).prodMk
    (((intrinsicFlow_contDiff ψ hψ hSmooth).comp
      (contDiff_id.prodMk (contDiff_const.sub contDiff_fst))).snd.sub contDiff_const)

#print axioms intrinsicFlow_vertical_drift
#print axioms intrinsicFlow_contDiff
#print axioms intrinsicChart_contDiff
#print axioms intrinsicChart_symm_contDiff

end
end RicciVerification.L1Endpoint
