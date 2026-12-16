/-
The translation/modulation representation-law argument is adapted from
`LinearMap.polarizedSchroedinger` in
TauCeti/RepresentationTheory/Heisenberg/Schroedinger/Basic.lean,
TauCeti revision c7c4564a2d2b8569c6b0b754ab2de02515355909.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0, as in LICENSES/Apache-2.0.txt.
Authors of the reused argument: The Tau Ceti contributors.
-/
module

public import RicciVerification.HilbertVerticalLp
public import RicciVerification.HilbertVerticalBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual central Fourier-fiber operators

The action is the source's nonsymmetric Heisenberg law over the integers:
`rho_theta(a,b,z) f(x,y) = exp(-i*theta*(z+x dot b))*f(x+a,y+b)`.
The `lp` restriction is proved isometric, and the representation law is a
coordinate-level adaptation of Tau Ceti's polarized Schrödinger proof.
The pointwise weighted estimate below follows from these genuine operators.
It has no spectral or Poincare conclusion among its hypotheses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal

namespace RicciVerification.HilbertVertical

noncomputable section

abbrev HorizontalIndex (m : ℕ) := (Fin m → ℤ) × (Fin m → ℤ)

def thetaPhase (θ : ℝ) (z : ℤ) : ℂ := phase (-θ * (z : ℝ))

@[simp] theorem thetaPhase_zero (θ : ℝ) : thetaPhase θ 0 = 1 := by simp [thetaPhase]
@[simp] theorem norm_thetaPhase (θ : ℝ) (z : ℤ) : ‖thetaPhase θ z‖ = 1 := norm_phase _

theorem thetaPhase_add (θ : ℝ) (z z' : ℤ) :
    thetaPhase θ (z + z') = thetaPhase θ z * thetaPhase θ z' := by
  simp only [thetaPhase, Int.cast_add, mul_add, phase_add]

def fiberOperator {m : ℕ} (θ : ℝ) (h : Lattice.Point m) :
    Vec (HorizontalIndex m) →ₗᵢ[ℂ] Vec (HorizontalIndex m) :=
  modulate (fun q : HorizontalIndex m => thetaPhase θ (h.z + ∑ j, q.1 j * h.y j))
      (fun q => norm_thetaPhase _ _) *
    permute (Equiv.addRight (h.x, h.y))

@[simp] theorem fiberOperator_apply {m : ℕ} (θ : ℝ) (h : Lattice.Point m)
    (f : Vec (HorizontalIndex m)) (q : HorizontalIndex m) :
    fiberOperator θ h f q =
      thetaPhase θ (h.z + ∑ j, q.1 j * h.y j) * f (q + (h.x, h.y)) := rfl

theorem fiberOperator_one (m : ℕ) (θ : ℝ) :
    fiberOperator θ (1 : Lattice.Point m) = 1 := by
  have hz : ((1 : Lattice.Point m).x, (1 : Lattice.Point m).y) = (0 : HorizontalIndex m) := rfl
  ext f q
  simp [hz]

/-- Genuine representation law for the exact integer group and its actual
translation/modulation operators. -/
theorem fiberOperator_mul {m : ℕ} (θ : ℝ) (h k : Lattice.Point m) :
    fiberOperator θ (h * k) = fiberOperator θ h * fiberOperator θ k := by
  ext f q
  have harg :
      (h * k).z + (∑ j, q.1 j * (h * k).y j) =
        (h.z + ∑ j, q.1 j * h.y j) +
          (k.z + ∑ j, (q + (h.x, h.y)).1 j * k.y j) := by
    simp only [Lattice.mul_z, Lattice.mul_y, Prod.fst_add, Pi.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hshift : q + ((h * k).x, (h * k).y) = (q + (h.x, h.y)) + (k.x, k.y) := by
    ext j <;> simp [add_assoc]
  change thetaPhase θ ((h * k).z + ∑ j, q.1 j * (h * k).y j) *
      f (q + ((h * k).x, (h * k).y)) =
    thetaPhase θ (h.z + ∑ j, q.1 j * h.y j) *
      (thetaPhase θ (k.z + ∑ j, (q + (h.x, h.y)).1 j * k.y j) *
        f ((q + (h.x, h.y)) + (k.x, k.y)))
  rw [harg, thetaPhase_add, hshift, mul_assoc]

def fiberRepresentation (m : ℕ) (θ : ℝ) :
    Lattice.Point m →* (Vec (HorizontalIndex m) →ₗᵢ[ℂ] Vec (HorizontalIndex m)) where
  toFun := fiberOperator θ
  map_one' := fiberOperator_one m θ
  map_mul' := fiberOperator_mul θ

@[simp] theorem fiberRepresentation_apply {m : ℕ} (θ : ℝ) (h : Lattice.Point m) :
    fiberRepresentation m θ h = fiberOperator θ h := rfl

theorem fiber_center {m : ℕ} (θ : ℝ) (z : ℤ) (f : Vec (HorizontalIndex m)) :
    fiberOperator θ (Z m z) f = thetaPhase θ z • f := by
  ext q
  simp [Z]
  left
  change f (q + (0 : HorizontalIndex m)) = f q
  rw [add_zero]

theorem fiber_center_pow {m : ℕ} (θ : ℝ) (z : ℤ) (n : ℕ)
    (f : Vec (HorizontalIndex m)) :
    ((fiberOperator θ (Z m z))^n) f = thetaPhase θ ((n : ℤ) * z) • f := by
  change (((fiberRepresentation m θ) (Z m z))^n) f = _
  rw [← map_pow, Z_pow, fiberRepresentation_apply, fiber_center]

theorem fiber_commutator_phase {m : ℕ} (θ : ℝ) (j : Fin m)
    (f : Vec (HorizontalIndex m)) (n : ℕ) :
    ((fiberOperator θ (X j 1))^n) (((fiberOperator θ (Y j 1))^n) f) =
      thetaPhase θ (n^2 : ℤ) •
        ((fiberOperator θ (Y j 1))^n) (((fiberOperator θ (X j 1))^n) f) := by
  have he := congrArg (fiberRepresentation m θ) (horizontal_power_commutation j n)
  simp only [map_mul, map_pow, fiberRepresentation_apply] at he
  have hf := congrArg (fun L : Vec (HorizontalIndex m) →ₗᵢ[ℂ] Vec (HorizontalIndex m) => L f) he
  simpa only [LinearIsometry.coe_mul, Function.comp_apply, fiber_center_pow,
    mul_one, Nat.cast_pow] using hf

/-- The pointwise weighted estimate needed before finite Parseval. All
operators are actual lattice shifts and phase multipliers. -/
theorem fiber_weighted_estimate {m : ℕ} (θ : ℝ) (hθ : |θ| ≤ 4) (j : Fin m)
    (f : Vec (HorizontalIndex m)) (K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 K, modeTerm θ k) * ‖f‖^2 ≤
      4608 * (‖fiberOperator θ (X j 1) f - f‖^2 +
        ‖fiberOperator θ (Y j 1) f - f‖^2) := by
  by_cases ht : θ = 0
  · subst θ
    simp only [modeTerm, mul_zero, phase_zero, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_div, Finset.sum_const_zero, zero_mul]
    positivity
  have hδ : 0 < |θ| := abs_pos.mpr ht
  obtain ⟨n, hn, hlo, hhi⟩ := exists_square_band hδ hθ
  have habs : |-θ * ((n^2 : ℤ) : ℝ)| = (n : ℝ)^2 * |θ| := by
    rw [abs_mul, abs_neg]
    push_cast
    rw [abs_of_nonneg (sq_nonneg (n : ℝ))]
    ring
  have hgap : (1 : ℝ) / 4 ≤ ‖thetaPhase θ (n^2 : ℤ) - 1‖ := by
    apply phase_gap
    · simpa only [habs] using hlo
    · simpa only [habs] using hhi
  have hgap2 : (1 : ℝ) / 16 ≤ ‖thetaPhase θ (n^2 : ℤ) - 1‖^2 := by
    have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg _)).mpr hgap
    norm_num at hs
    exact hs
  have he := phase_commutator_squared_bound (fiberOperator θ (X j 1))
    (fiberOperator θ (Y j 1)) f n (thetaPhase θ (n^2 : ℤ))
      (fiber_commutator_phase θ j f n)
  have hgapmul := mul_le_mul_of_nonneg_right hgap2 (sq_nonneg ‖f‖)
  have hnorm : ‖f‖^2 ≤ 128 * (n : ℝ)^2 *
      (‖fiberOperator θ (X j 1) f - f‖^2 + ‖fiberOperator θ (Y j 1) f - f‖^2) := by
    nlinarith
  have hw := mul_le_mul_of_nonneg_right (frequency_weight_partial_bound θ K) (sq_nonneg ‖f‖)
  have hnscaled := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 9 * |θ| by positivity)
  have hband := mul_le_mul_of_nonneg_right hhi
    (add_nonneg (sq_nonneg ‖fiberOperator θ (X j 1) f - f‖)
      (sq_nonneg ‖fiberOperator θ (Y j 1) f - f‖))
  nlinarith

#print axioms fiberOperator
#print axioms fiberRepresentation
#print axioms fiber_commutator_phase
#print axioms fiber_weighted_estimate

end
end RicciVerification.HilbertVertical
