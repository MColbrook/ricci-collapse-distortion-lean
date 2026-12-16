module

public import RicciVerification.LatticeBalls
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual commutators and the unitary telescoping estimate

These are the algebraic and norm estimates used in the paper's Hilbert
appendix. They do not assume a vertical inequality or a spectral conclusion.
The integer group is the concrete source lattice already checked in
`LatticeBalls`; its realification reuses the checked rectangular commutator.
Mathlib's linear-isometry and norm infrastructure is reused under Apache-2.0.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace RicciVerification.HilbertVertical

noncomputable section

open RicciVerification.Lattice

def X {m : ℕ} (j : Fin m) (a : ℤ) : Point m := ⟨Pi.single j a, 0, 0⟩
def Y {m : ℕ} (j : Fin m) (b : ℤ) : Point m := ⟨0, Pi.single j b, 0⟩
def Z (m : ℕ) (c : ℤ) : Point m := ⟨0, 0, c⟩

@[simp] theorem realify_X {m : ℕ} (j : Fin m) (a : ℤ) :
    realify (X j a) = heisenbergX j (a : ℝ) := by
  ext i <;> simp [realify, X, heisenbergX, Pi.single_apply, eq_comm]

@[simp] theorem realify_Y {m : ℕ} (j : Fin m) (b : ℤ) :
    realify (Y j b) = heisenbergY j (b : ℝ) := by
  ext i <;> simp [realify, Y, heisenbergY, Pi.single_apply, eq_comm]

@[simp] theorem realify_Z (m : ℕ) (c : ℤ) :
    realify (Z m c) = heisenbergZ m (c : ℝ) := by ext i <;> simp [realify, Z, heisenbergZ]

theorem rectangle_commutator {m : ℕ} (j : Fin m) (a b : ℤ) :
    X j a * Y j b * (X j a)⁻¹ * (Y j b)⁻¹ = Z m (a * b) := by
  apply realify_injective m
  simp only [realify_mul, realify_inv, realify_X, realify_Y, realify_Z]
  change heisenbergCommutator (heisenbergX j (a : ℝ)) (heisenbergY j (b : ℝ)) = _
  rw [heisenberg_rectangle_commutator]
  norm_cast

@[simp] theorem X_zero {m : ℕ} (j : Fin m) : X j 0 = 1 := by
  ext i <;> simp [X]

@[simp] theorem Y_zero {m : ℕ} (j : Fin m) : Y j 0 = 1 := by
  ext i <;> simp [Y]

@[simp] theorem Z_zero (m : ℕ) : Z m 0 = 1 := by ext i <;> simp [Z]

theorem X_add {m : ℕ} (j : Fin m) (a b : ℤ) : X j (a + b) = X j a * X j b := by
  apply Point.ext
  · funext i
    by_cases hi : i = j <;> simp [X, Pi.single_apply, hi]
  · funext i; simp [X]
  · simp [X]

theorem Y_add {m : ℕ} (j : Fin m) (a b : ℤ) : Y j (a + b) = Y j a * Y j b := by
  apply Point.ext
  · funext i; simp [Y]
  · funext i
    by_cases hi : i = j <;> simp [Y, Pi.single_apply, hi]
  · simp [Y]

theorem Z_add (m : ℕ) (a b : ℤ) : Z m (a + b) = Z m a * Z m b := by
  ext i <;> simp [Z]

theorem X_pow {m : ℕ} (j : Fin m) (a : ℤ) (n : ℕ) : (X j a)^n = X j ((n : ℤ) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← X_add]; congr 1; push_cast; ring

theorem Y_pow {m : ℕ} (j : Fin m) (a : ℤ) (n : ℕ) : (Y j a)^n = Y j ((n : ℤ) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← Y_add]; congr 1; push_cast; ring

theorem Z_pow (m : ℕ) (a : ℤ) (n : ℕ) : (Z m a)^n = Z m ((n : ℤ) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← Z_add]; congr 1; push_cast; ring

/-- The appendix's exact `A^j B^j = C^(j²) B^j A^j` relation in the source lattice. -/
theorem horizontal_power_commutation {m : ℕ} (j : Fin m) (n : ℕ) :
    (X j 1)^n * (Y j 1)^n = (Z m 1)^(n^2) * (Y j 1)^n * (X j 1)^n := by
  have hr := rectangle_commutator j (n : ℤ) (n : ℤ)
  have he := congrArg (fun q : Point m => q * Y j (n : ℤ) * X j (n : ℤ)) hr
  simp only [mul_assoc, inv_mul_cancel, mul_one] at he
  rw [X_pow, Y_pow, Z_pow]
  simpa only [mul_one, Nat.cast_pow, Nat.cast_mul, pow_two, mul_assoc] using he

section NormEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_sub_triangle (u v w : E) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
  simpa only [dist_eq_norm] using dist_triangle u v w

/-- Telescoping the actual powers of a linear isometry. -/
theorem power_displacement_le (A : E →ₗᵢ[ℂ] E) (v : E) (n : ℕ) :
    ‖(A^n) v - v‖ ≤ (n : ℝ) * ‖A v - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearIsometry.coe_mul, Function.comp_apply]
    have ht := norm_sub_triangle (A ((A^n) v)) (A v) v
    have he : ‖A ((A^n) v) - A v‖ = ‖(A^n) v - v‖ := by
      rw [← map_sub, A.norm_map]
    rw [he] at ht
    push_cast
    nlinarith

/-- No commutation assumption is needed for the telescoping norm estimate. -/
theorem commutator_displacement_le (A B : E →ₗᵢ[ℂ] E) (v : E) (n : ℕ) :
    ‖(A^n) ((B^n) v) - (B^n) ((A^n) v)‖ ≤
      2 * (n : ℝ) * (‖A v - v‖ + ‖B v - v‖) := by
  have hAB := norm_sub_triangle ((A^n) ((B^n) v)) ((A^n) v) v
  have hBA := norm_sub_triangle ((B^n) ((A^n) v)) ((B^n) v) v
  have hA : ‖(A^n) ((B^n) v) - (A^n) v‖ = ‖(B^n) v - v‖ := by
    rw [← map_sub, (A^n).norm_map]
  have hB : ‖(B^n) ((A^n) v) - (B^n) v‖ = ‖(A^n) v - v‖ := by
    rw [← map_sub, (B^n).norm_map]
  rw [hA] at hAB
  rw [hB] at hBA
  have ht := norm_sub_triangle ((A^n) ((B^n) v)) v ((B^n) ((A^n) v))
  rw [norm_sub_rev v] at ht
  nlinarith [power_displacement_le A v n, power_displacement_le B v n]

/-- A derived phase relation converts the commutator estimate to a norm bound.
The hypothesis is the algebraic action identity, not a spectral estimate. -/
theorem phase_commutator_bound (A B : E →ₗᵢ[ℂ] E) (v : E) (n : ℕ) (c : ℂ)
    (hphase : (A^n) ((B^n) v) = c • (B^n) ((A^n) v)) :
    ‖c - 1‖ * ‖v‖ ≤ 2 * (n : ℝ) * (‖A v - v‖ + ‖B v - v‖) := by
  have he : ‖(A^n) ((B^n) v) - (B^n) ((A^n) v)‖ = ‖c - 1‖ * ‖v‖ := by
    rw [hphase]
    have hv : c • (B^n) ((A^n) v) - (B^n) ((A^n) v) =
        (c - 1) • (B^n) ((A^n) v) := by simp [sub_smul]
    rw [hv, norm_smul, (B^n).norm_map, (A^n).norm_map]
  rw [← he]
  exact commutator_displacement_le A B v n

theorem phase_commutator_squared_bound (A B : E →ₗᵢ[ℂ] E) (v : E) (n : ℕ) (c : ℂ)
    (hphase : (A^n) ((B^n) v) = c • (B^n) ((A^n) v)) :
    ‖c - 1‖^2 * ‖v‖^2 ≤
      8 * (n : ℝ)^2 * (‖A v - v‖^2 + ‖B v - v‖^2) := by
  have h := phase_commutator_bound A B v n c hphase
  have hs := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by positivity)).mpr h
  have ha := sq_nonneg (‖A v - v‖ - ‖B v - v‖)
  have hn := mul_nonneg (sq_nonneg (n : ℝ)) ha
  nlinarith

end NormEstimates

#print axioms rectangle_commutator
#print axioms horizontal_power_commutation
#print axioms power_displacement_le
#print axioms commutator_displacement_le
#print axioms phase_commutator_squared_bound

end
end RicciVerification.HilbertVertical
