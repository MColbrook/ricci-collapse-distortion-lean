/-
The Gaussian packets and their exact Schrödinger matrix coefficient reuse
TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp and
TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.MatrixElement,
revision c7c4564a2d2b8569c6b0b754ab2de02515355909.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0, as in LICENSES/Apache-2.0.txt.
Authors of the reused arguments: The Tau Ceti contributors.
-/
module

public import RicciVerification.HilbertVerticalFrequency
public import RicciVerification.LatticeEstimates
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.MatrixElement
public import TauCeti.MeasureTheory.Function.Lp.Modulation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual Gaussian wave packets for the sharp Hilbert upper bound

The packet is `exp(i*y*u) ψ₀(u+x)`, where `ψ₀` is the canonical checked
unit Gaussian Hermite function. We prove its membership, normalization,
pair inner products and horizontal error from actual integrals. These are
not wave-packet estimates among the assumptions of a construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory RicciVerification.HilbertVertical

namespace RicciVerification.HilbertUpper

noncomputable section

abbrev LineHilbert := Lp ℂ 2 (volume : Measure ℝ)

def oneFunction (x y u : ℝ) : ℂ := phase (y * u) * (TauCeti.hermiteFunction 0 (u + x) : ℂ)

theorem memLp_oneFunction (x y : ℝ) : MemLp (oneFunction x y) 2 (volume : Measure ℝ) := by
  have h := (TauCeti.memLp_two_hermiteFunction 0).ofReal.cexp_ofReal_mul_I_mul_comp_add_right x y 0
  convert h using 1
  funext u
  simp [oneFunction, phase, mul_comm]

def onePacket (x y : ℝ) : LineHilbert := (memLp_oneFunction x y).toLp (oneFunction x y)

theorem coeFn_onePacket (x y : ℝ) :
    ⇑(onePacket x y) =ᵐ[volume] oneFunction x y := MemLp.coeFn_toLp _

theorem L2_norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ u, ‖f u‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f u)).symm

theorem onePacket_norm_sq (x y : ℝ) : ‖onePacket x y‖^2 = 1 := by
  rw [L2_norm_sq_integral]
  calc
    _ = ∫ u : ℝ, (TauCeti.hermiteFunction 0 (u + x))^2 := by
      apply integral_congr_ae
      filter_upwards [coeFn_onePacket x y] with u hu
      rw [hu]
      simp only [oneFunction, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ u : ℝ, (TauCeti.hermiteFunction 0 u)^2 :=
      integral_add_right_eq_self (fun u : ℝ => (TauCeti.hermiteFunction 0 u)^2) x
    _ = 1 := by
      simpa only [pow_two] using TauCeti.integral_hermiteFunction_zero_mul_self

@[simp] theorem norm_onePacket (x y : ℝ) : ‖onePacket x y‖ = 1 := by
  nlinarith [onePacket_norm_sq x y, norm_nonneg (onePacket x y)]

theorem conj_phase (t : ℝ) : conj (phase t) = phase (-t) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  congr 1
  ring

theorem zero_hermite_coefficient (x y z : ℝ) :
    TauCeti.hermiteMatrixElement 0 0 x y z =
      phase (z - x * y / 2) * (Real.exp (-(x^2 + y^2) / 4) : ℂ) := by
  rw [TauCeti.hermiteMatrixElement_of_le (by omega : 0 ≤ 0)]
  simp [Polynomial.laguerre_zero, phase]
  <;> congr 2 <;> ring

theorem onePacket_inner (x y x' y' : ℝ) :
    inner ℂ (onePacket x y) (onePacket x' y') =
      phase (-(y' - y) * x - (x' - x) * (y' - y) / 2) *
        (Real.exp (-((x' - x)^2 + (y' - y)^2) / 4) : ℂ) := by
  have hphase (u : ℝ) : phase (y' * u) * phase (-(y * u)) = phase ((y' - y) * u) := by
    rw [← phase_add]
    congr 1
    ring
  rw [L2.inner_def]
  calc
    _ = ∫ u : ℝ, phase ((y' - y) * u) *
        (TauCeti.hermiteFunction 0 (u + x) : ℂ) * TauCeti.hermiteFunction 0 (u + x') := by
      apply integral_congr_ae
      filter_upwards [coeFn_onePacket x y, coeFn_onePacket x' y'] with u hu hv
      rw [hu, hv]
      simp only [RCLike.inner_apply, oneFunction, map_mul, conj_phase, Complex.conj_ofReal]
      rw [← hphase]
      ring
    _ = ∫ u : ℝ, (TauCeti.hermiteFunction 0 u : ℂ) *
        (phase (-(y' - y) * x + (y' - y) * u) *
          TauCeti.hermiteFunction 0 (u + (x' - x))) := by
      rw [← integral_add_right_eq_self
        (fun u : ℝ => phase ((y' - y) * u) *
          (TauCeti.hermiteFunction 0 (u + x) : ℂ) * TauCeti.hermiteFunction 0 (u + x')) (-x)]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [show (u + -x) + x = u by ring,
        show (u + -x) + x' = u + (x' - x) by ring,
        show (y' - y) * (u + -x) = -(y' - y) * x + (y' - y) * u by ring]
      ring
    _ = TauCeti.hermiteMatrixElement 0 0 (x' - x) (y' - y) (-(y' - y) * x) := by
      rw [TauCeti.hermiteMatrixElement_eq_integral]
      apply integral_congr_ae
      filter_upwards [] with u
      simp [phase, mul_comm]
    _ = _ := zero_hermite_coefficient _ _ _

theorem onePacket_inner_same_y (x x' y : ℝ) :
    inner ℂ (onePacket x y) (onePacket x' y) = (Real.exp (-(x' - x)^2 / 4) : ℂ) := by
  rw [onePacket_inner]
  simp

theorem onePacket_inner_zero_x (y y' : ℝ) :
    inner ℂ (onePacket 0 y) (onePacket 0 y') = (Real.exp (-(y' - y)^2 / 4) : ℂ) := by
  rw [onePacket_inner]
  simp

theorem onePacket_translation_bound (x x' y : ℝ) :
    ‖onePacket x y - onePacket x' y‖ ≤ |x' - x| := by
  have hsq := norm_sub_sq (𝕜 := ℂ) (onePacket x y) (onePacket x' y)
  rw [norm_onePacket, norm_onePacket, onePacket_inner_same_y, RCLike.re_to_complex, Complex.ofReal_re] at hsq
  have hexp := Real.add_one_le_exp ((-((x' - x)^2)) / 4)
  have habs : 0 ≤ |x' - x| := abs_nonneg _
  have hnorm := norm_nonneg (onePacket x y - onePacket x' y)
  have hb : ‖onePacket x y - onePacket x' y‖^2 ≤ |x' - x|^2 := by
    nlinarith [sq_abs (x' - x), sq_nonneg (x' - x)]
  exact (sq_le_sq₀ hnorm habs).mp hb

theorem onePacket_modulation_bound (y y' : ℝ) :
    ‖onePacket 0 y - onePacket 0 y'‖ ≤ |y' - y| := by
  have hsq := norm_sub_sq (𝕜 := ℂ) (onePacket 0 y) (onePacket 0 y')
  rw [norm_onePacket, norm_onePacket, onePacket_inner_zero_x, RCLike.re_to_complex, Complex.ofReal_re] at hsq
  have hexp := Real.add_one_le_exp ((-((y' - y)^2)) / 4)
  have hb : ‖onePacket 0 y - onePacket 0 y'‖^2 ≤ |y' - y|^2 := by
    nlinarith [sq_abs (y' - y), sq_nonneg (y' - y)]
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hb

/-- Genuine horizontal packet error, obtained from the checked Gaussian
matrix coefficient and the triangle inequality. -/
theorem onePacket_horizontal_bound (x y : ℝ) :
    ‖onePacket x y - onePacket 0 0‖ ≤ |x| + |y| := by
  have ht : ‖onePacket x y - onePacket 0 0‖ ≤
      ‖onePacket x y - onePacket 0 y‖ + ‖onePacket 0 y - onePacket 0 0‖ := by
    simpa only [dist_eq_norm] using dist_triangle (onePacket x y) (onePacket 0 y) (onePacket 0 0)
  have hx := onePacket_translation_bound x 0 y
  have hy := onePacket_modulation_bound y 0
  simpa only [zero_sub, abs_neg] using ht.trans (add_le_add hx hy)

#print axioms onePacket_norm_sq
#print axioms onePacket_inner
#print axioms onePacket_horizontal_bound

end
end RicciVerification.HilbertUpper
