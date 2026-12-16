module

public import RicciVerification.L1IntrinsicDerivative
public import RicciVerification.L1CharacteristicTiles
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual derivative-support control for the nonnegative graph bumps.
A zero of a nonnegative function is a genuine local minimum, so its
(actual, or junk-valued) first derivative is zero. This removes distant
inverse-characteristic times from later uniform bump estimates. Reuse:
Mathlib's IsLocalMin.fderiv_eq_zero, Apache-2.0. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Filter
open scoped NNReal Topology
namespace RicciVerification.L1Endpoint
noncomputable section

lemma nonnegative_fderiv_zero (f : ℝ × ℝ → ℝ) (hf : ∀ w, 0 ≤ f w)
    (q : ℝ × ℝ) (hq : f q = 0) : fderiv ℝ f q = 0 := by
  have hm : IsLocalMin f q := by
    show ∀ᶠ w in 𝓝 q, f q ≤ f w
    exact Filter.Eventually.of_forall fun w => by rw [hq];exact hf w
  exact hm.fderiv_eq_zero

lemma graphVerticalDerivative_support (f : ℝ × ℝ → ℝ) (hf : ∀ w, 0 ≤ f w) :
    Function.support (graphVerticalDerivative f) ⊆ Function.support f := by
  intro q hq hzero
  apply hq
  change fderiv ℝ f q ((0 : ℝ),1) = 0
  rw [nonnegative_fderiv_zero f hf q hzero]
  rfl

lemma graphIntrinsicDerivative_support (ψ f : ℝ × ℝ → ℝ) (hf : ∀ w, 0 ≤ f w) :
    Function.support (graphIntrinsicDerivative ψ f) ⊆ Function.support f := by
  intro q hq hzero
  apply hq
  change fderiv ℝ f q (intrinsicField ψ q) = 0
  rw [nonnegative_fderiv_zero f hf q hzero]
  rfl

/-- The actual vertical derivative of a nonnegative inserted bump is
supported inside its true open characteristic tile. -/
theorem characteristicBump_vertical_support_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z A W H : ℝ) (hA : 0 ≤ A) (hW : 0 < W) (hH : 0 < H)
    {β : ℝ × ℝ → ℝ} (hβ : ∀ q, 0 ≤ β q)
    (hβs : Function.support β ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    Function.support (graphVerticalDerivative (characteristicBump ψ hψ (x,z) A W H β)) ⊆
      characteristicTile ψ hψ x W z H :=
  (graphVerticalDerivative_support _ (fun w => mul_nonneg hA (hβ _))).trans
    (characteristicBump_support_tile ψ hψ x z A W H hW hH hβs)

/-- The same genuine support control for the intrinsic first derivative. -/
theorem characteristicBump_intrinsic_support_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z A W H : ℝ) (hA : 0 ≤ A) (hW : 0 < W) (hH : 0 < H)
    {β : ℝ × ℝ → ℝ} (hβ : ∀ q, 0 ≤ β q)
    (hβs : Function.support β ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    Function.support (graphIntrinsicDerivative ψ (characteristicBump ψ hψ (x,z) A W H β)) ⊆
      characteristicTile ψ hψ x W z H :=
  (graphIntrinsicDerivative_support ψ _ (fun w => mul_nonneg hA (hβ _))).trans
    (characteristicBump_support_tile ψ hψ x z A W H hW hH hβs)

#print axioms nonnegative_fderiv_zero
#print axioms characteristicBump_vertical_support_tile
#print axioms characteristicBump_intrinsic_support_tile

end
end RicciVerification.L1Endpoint
