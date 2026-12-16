module

public import RicciVerification.L1IntrinsicFlow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Intrinsic derivatives of the actual graph field and actual flow.
In particular the correction identity is Naor--Young, Foliated corona
decompositions, Section3.2, equation(98), in the source coordinates.
These are exact calculus identities; no almost orthogonality or special
graph estimates are assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped NNReal
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual vertical partial derivative on the real graph plane. -/
def graphVerticalDerivative (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ f q (0,1)

/-- Actual directional derivative along (1,-ψ). -/
def graphIntrinsicDerivative (ψ f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ f q (intrinsicField ψ q)

/-- The intrinsic derivative is genuinely the derivative along the
already constructed characteristic curve. -/
theorem graphIntrinsicDerivative_along_flow {ψ f : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f (intrinsicFlow ψ hψ q s)) :
    HasDerivAt (fun t => f (intrinsicFlow ψ hψ q t))
      (graphIntrinsicDerivative ψ f (intrinsicFlow ψ hψ q s)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s (intrinsicFlow_hasDerivAt ψ hψ q s)

lemma graphIntrinsicDerivative_change_field (φ ψ f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphIntrinsicDerivative φ f q = graphIntrinsicDerivative ψ f q+
      (ψ q-φ q)*graphVerticalDerivative f q := by
  have he : intrinsicField φ q = intrinsicField ψ q+(ψ q-φ q) • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext
    · change (1 : ℝ) = 1+(ψ q-φ q)*0
      ring
    · change -φ q = -ψ q+(ψ q-φ q)*1
      ring
  simp only [graphIntrinsicDerivative,he,map_add,map_smul,smul_eq_mul,
    graphVerticalDerivative]

lemma graphIntrinsicDerivative_add {ψ f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    graphIntrinsicDerivative ψ (f+g) q =
      graphIntrinsicDerivative ψ f q+graphIntrinsicDerivative ψ g q := by
  unfold graphIntrinsicDerivative
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

/-- Exact source correction identity for a genuine graph perturbation β.
All derivatives are those of the actual functions, not independent
symbolic coefficient declarations. -/
theorem graphIntrinsicDerivative_correction {ψ β : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ q) (hβ : DifferentiableAt ℝ β q) :
    graphIntrinsicDerivative (ψ+β) (ψ+β) q-graphIntrinsicDerivative ψ ψ q =
      graphIntrinsicDerivative ψ β q-β q*graphVerticalDerivative (ψ+β) q := by
  rw [graphIntrinsicDerivative_change_field (ψ+β) ψ,
    graphIntrinsicDerivative_add hψ hβ]
  simp only [Pi.add_apply]
  ring

#print axioms graphIntrinsicDerivative_along_flow
#print axioms graphIntrinsicDerivative_change_field
#print axioms graphIntrinsicDerivative_correction

end
end RicciVerification.L1Endpoint
