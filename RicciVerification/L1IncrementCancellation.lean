module

public import RicciVerification.L1AdaptedNorm
public import RicciVerification.L1DerivativeSupport
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-! Genuine divergence identity and exact cancellation of source graph
increments. The flux and intrinsic increment are displayed actual
functions. Canonical integration of compactly supported C1 directional
derivatives (Tau Ceti contributors, Apache-2.0) gives zero mean, also on
each actual supporting tile. No almost-orthogonality or energy estimate
is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

local instance planeVolumeHaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

def intrinsicIncrement (ψ β : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphIntrinsicDerivative (ψ+β) (ψ+β) q-graphIntrinsicDerivative ψ ψ q

def graphIncrementFlux (ψ β : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ψ q*β q+(1/2 : ℝ)*(β q*β q)

lemma graphIncrementFlux_hasFDerivAt {ψ β : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ q) (hβ : DifferentiableAt ℝ β q) :
    HasFDerivAt (graphIncrementFlux ψ β)
      (ψ q • fderiv ℝ β q+β q • fderiv ℝ ψ q+
        (1/2 : ℝ) • (β q • fderiv ℝ β q+β q • fderiv ℝ β q)) q := by
  change HasFDerivAt (fun i => ψ i*β i+(1/2 : ℝ)*(β i*β i)) _ q
  simpa only [graphIncrementFlux,Pi.add_def,Pi.mul_def,Pi.smul_def,smul_eq_mul] using
    ((hψ.hasFDerivAt.mul hβ.hasFDerivAt).add
      ((hβ.hasFDerivAt.mul hβ.hasFDerivAt).const_smul (1/2 : ℝ)))

lemma graphIncrementFlux_verticalDerivative {ψ β : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ q) (hβ : DifferentiableAt ℝ β q) :
    graphVerticalDerivative (graphIncrementFlux ψ β) q =
      ψ q*graphVerticalDerivative β q+β q*graphVerticalDerivative ψ q+
        β q*graphVerticalDerivative β q := by
  unfold graphVerticalDerivative
  rw [(graphIncrementFlux_hasFDerivAt hψ hβ).fderiv]
  change ψ q*fderiv ℝ β q (0,1)+β q*fderiv ℝ ψ q (0,1)+
    (1/2 : ℝ)*(β q*fderiv ℝ β q (0,1)+β q*fderiv ℝ β q (0,1)) = _
  ring

/-- The exact nonlinear source increment is an actual Euclidean
horizontal derivative minus an actual vertical flux derivative. -/
theorem intrinsicIncrement_divergence {ψ β : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ q) (hβ : DifferentiableAt ℝ β q) :
    intrinsicIncrement ψ β q = fderiv ℝ β q ((1 : ℝ),0)-
      graphVerticalDerivative (graphIncrementFlux ψ β) q := by
  have hh := graph_derivative_decomposition ψ β q ((1 : ℝ),0)
  have hz : graphVerticalDerivative (ψ+β) q =
      graphVerticalDerivative ψ q+graphVerticalDerivative β q := by
    unfold graphVerticalDerivative
    rw [(hψ.hasFDerivAt.add hβ.hasFDerivAt).fderiv]
    rfl
  unfold intrinsicIncrement
  rw [graphIntrinsicDerivative_correction hψ hβ,
    graphIncrementFlux_verticalDerivative hψ hβ,hz]
  nlinarith only [hh]

lemma graphIncrementFlux_contDiff {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hβ : ContDiff ℝ 1 β) :
    ContDiff ℝ 1 (graphIncrementFlux ψ β) :=
  (hψ.mul hβ).add ((hβ.mul hβ).const_smul (1/2 : ℝ))

lemma graphIncrementFlux_hasCompactSupport {ψ β : ℝ × ℝ → ℝ}
    (hβ : HasCompactSupport β) : HasCompactSupport (graphIncrementFlux ψ β) :=
  hβ.mono_of_eq_zero (fun q hq => by simp only [graphIncrementFlux,hq,mul_zero,zero_mul,add_zero])

lemma intrinsicIncrement_integrable {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β) :
    Integrable (intrinsicIncrement ψ β) := by
  have h1 := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hβ hc ((1 : ℝ),0)
  have h2 := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume)
    (graphIncrementFlux_contDiff hψ hβ) (graphIncrementFlux_hasCompactSupport hc) ((0 : ℝ),1)
  convert h1.sub h2 using 1
  funext q
  exact intrinsicIncrement_divergence (hψ.differentiable (by norm_num) q)
    (hβ.differentiable (by norm_num) q)

/-- Exact zero mean of the actual nonlinear compactly supported
increment; this is the cancellation used before any almost-orthogonality. -/
theorem intrinsicIncrement_integral_zero {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β) :
    (∫ q : ℝ × ℝ, intrinsicIncrement ψ β q) = 0 := by
  have he : intrinsicIncrement ψ β = (fun q => fderiv ℝ β q ((1 : ℝ),0))-
      (fun q => fderiv ℝ (graphIncrementFlux ψ β) q ((0 : ℝ),1)) := by
    funext q
    exact intrinsicIncrement_divergence (hψ.differentiable (by norm_num) q)
      (hβ.differentiable (by norm_num) q)
  rw [he]
  change (∫ q : ℝ × ℝ, fderiv ℝ β q ((1 : ℝ),0)-
    fderiv ℝ (graphIncrementFlux ψ β) q ((0 : ℝ),1)) = 0
  rw [integral_sub
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hβ hc _)
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (graphIncrementFlux_contDiff hψ hβ) (graphIncrementFlux_hasCompactSupport hc) _),
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hβ hc,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (graphIncrementFlux_contDiff hψ hβ) (graphIncrementFlux_hasCompactSupport hc),sub_zero]

/-- Nonnegative actual inserted bumps have no increment support outside
their own support: all first derivatives vanish at their zero minima. -/
theorem intrinsicIncrement_support {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hβ : ContDiff ℝ 1 β) (hβ0 : ∀ q, 0 ≤ β q) :
    Function.support (intrinsicIncrement ψ β) ⊆ Function.support β := by
  intro q hq hzero
  have hd := nonnegative_fderiv_zero β hβ0 q hzero
  apply hq
  rw [intrinsicIncrement_divergence (hψ.differentiable (by norm_num) q)
    (hβ.differentiable (by norm_num) q),
    graphIncrementFlux_verticalDerivative (hψ.differentiable (by norm_num) q)
      (hβ.differentiable (by norm_num) q)]
  simp only [graphVerticalDerivative,hd,hzero,zero_mul,zero_add,add_zero]
  change (0 : ℝ)-ψ q*0 = 0
  ring

/-- In particular each source cell increment has zero integral over its
actual supporting tile; D need only contain the actual bump support. -/
theorem intrinsicIncrement_setIntegral_zero {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β)
    (hβ0 : ∀ q, 0 ≤ β q) {D : Set (ℝ × ℝ)} (hD : Function.support β ⊆ D) :
    (∫ q in D, intrinsicIncrement ψ β q) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact intrinsicIncrement_integral_zero hψ hβ hc
  · intro q hq
    by_contra hn
    exact hq (hD (intrinsicIncrement_support hψ hβ hβ0 hn))

#print axioms intrinsicIncrement_divergence
#print axioms intrinsicIncrement_integral_zero
#print axioms intrinsicIncrement_support
#print axioms intrinsicIncrement_setIntegral_zero

end
end RicciVerification.L1Endpoint
