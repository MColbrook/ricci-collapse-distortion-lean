module

public import RicciVerification.L1TorusHeight
public import RicciVerification.L1DerivativeSupport
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Topology.Algebra.Support

/-! True derivative and energy agreement of the actual smooth periodic
source lift with the actual compact graph on its fundamental square.
Interior jets agree by local equality; boundary jets vanish by actual
nonnegative minima. No derivative matching is postulated. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graphPeriodize_fderiv_eq (ψ : CompactGraph) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    fderiv ℝ (graphPeriodize ψ) q = fderiv ℝ ψ q := by
  by_cases ho : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · have he : graphPeriodize ψ =ᶠ[𝓝 q] ψ := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ho] with w hw
      exact graphPeriodize_eq_unit ψ ⟨⟨hw.1.1.le,hw.1.2.le⟩,⟨hw.2.1.le,hw.2.2.le⟩⟩
    exact he.fderiv_eq
  · have hz : ψ q = 0 := by
      by_contra hn
      exact ho (ψ.support_unit hn)
    have hp : graphPeriodize ψ q = 0 := (graphPeriodize_eq_unit ψ hq).trans hz
    have hnonnegative (w : ℝ × ℝ) : 0 ≤ graphPeriodize ψ w := by
      rw [graphPeriodize_eq_fract]
      exact ψ.nonnegative _
    rw [nonnegative_fderiv_zero (graphPeriodize ψ) hnonnegative q hp,
      nonnegative_fderiv_zero ψ ψ.nonnegative q hz]

/-- Actual source intrinsic derivative agrees throughout the closed
fundamental square, including both pole-like boundary seams. -/
theorem graphPeriodize_intrinsicDerivative_eq (ψ : CompactGraph) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) q = graphIntrinsicDerivative ψ ψ q := by
  change (fderiv ℝ (graphPeriodize ψ) q) ((1 : ℝ),-graphPeriodize ψ q) =
    (fderiv ℝ ψ q) ((1 : ℝ),-ψ q)
  rw [graphPeriodize_fderiv_eq ψ hq,graphPeriodize_eq_unit ψ hq]

lemma compactGraph_intrinsicDerivative_contDiff (ψ : CompactGraph) :
    ContDiff ℝ ∞ (graphIntrinsicDerivative ψ ψ) := by
  change ContDiff ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ ψ q ((1 : ℝ),-ψ q))
  exact (ψ.smooth.contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) (by simp)).comp
    (contDiff_id.prodMk (contDiff_const.prodMk ψ.smooth.neg))

lemma compactGraph_intrinsic_sq_integrable (ψ : CompactGraph) :
    Integrable (fun q : ℝ × ℝ => (graphIntrinsicDerivative ψ ψ q)^2) := by
  have hc : HasCompactSupport (fun q : ℝ × ℝ => (graphIntrinsicDerivative ψ ψ q)^2) :=
    ψ.compact.mono_of_eq_zero (fun q hq => by
      have hd := nonnegative_fderiv_zero ψ ψ.nonnegative q hq
      have he : graphIntrinsicDerivative ψ ψ q = 0 := by unfold graphIntrinsicDerivative;rw [hd];rfl
      rw [he]
      norm_num)
  exact ((compactGraph_intrinsicDerivative_contDiff ψ).pow 2).continuous.integrable_of_hasCompactSupport hc

/-- Actual periodic-lift energy over the fundamental square equals the
actual compact source energy over the full real plane. -/
theorem graphPeriodize_intrinsic_energy_eq (ψ : CompactGraph) :
    (∫ q : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) q)^2) =
      ∫ q : ℝ × ℝ, (graphIntrinsicDerivative ψ ψ q)^2 := by
  calc
    _ = ∫ q : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        (graphIntrinsicDerivative ψ ψ q)^2 := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      intro q hq
      change (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) q)^2 = (graphIntrinsicDerivative ψ ψ q)^2
      rw [graphPeriodize_intrinsicDerivative_eq ψ ⟨⟨hq.1.1.le,hq.1.2⟩,⟨hq.2.1.le,hq.2.2⟩⟩]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
      have hz : ψ q = 0 := by
        by_contra hn
        have hu := ψ.support_unit hn
        exact hq ⟨⟨hu.1.1,hu.1.2.le⟩,⟨hu.2.1,hu.2.2.le⟩⟩
      have hd := nonnegative_fderiv_zero ψ ψ.nonnegative q hz
      have he : graphIntrinsicDerivative ψ ψ q = 0 := by unfold graphIntrinsicDerivative;rw [hd];rfl
      rw [he]
      norm_num)

/-- The actual periodic-lift squared intrinsic derivative is genuinely
integrable on the true unit square, rather than only junk-valued there. -/
theorem graphPeriodize_intrinsic_sq_integrableOn (ψ : CompactGraph) :
    IntegrableOn (fun q : ℝ × ℝ => (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) q)^2)
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  have hh : IntegrableOn (fun q : ℝ × ℝ => (graphIntrinsicDerivative ψ ψ q)^2)
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := (compactGraph_intrinsic_sq_integrable ψ).integrableOn
  apply hh.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
  change (graphIntrinsicDerivative ψ ψ q)^2 = (graphIntrinsicDerivative (graphPeriodize ψ) (graphPeriodize ψ) q)^2
  rw [graphPeriodize_intrinsicDerivative_eq ψ ⟨⟨hq.1.1.le,hq.1.2⟩,⟨hq.2.1.le,hq.2.2⟩⟩]

#print axioms graphPeriodize_fderiv_eq
#print axioms graphPeriodize_intrinsicDerivative_eq
#print axioms compactGraph_intrinsic_sq_integrable
#print axioms graphPeriodize_intrinsic_energy_eq
#print axioms graphPeriodize_intrinsic_sq_integrableOn

end
end RicciVerification.L1Endpoint
