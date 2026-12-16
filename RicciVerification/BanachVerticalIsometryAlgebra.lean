module

public import RicciVerification.BanachVerticalIsometryAverages
public import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Module

/-! Exact finite operator identities for actual Banach isometry means.
The symmetric average and band are concrete finite sums. The factorization
below is the algebraic bridge between the checked averaging q-gap sum and
actual central Heisenberg translations; no spectral assumption occurs. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
namespace RicciVerification.BanachVertical
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isometryAverage_add (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (u v : V) :
    isometryAverage C t (u + v) = isometryAverage C t u + isometryAverage C t v := by
  simp [isometryAverage, map_add, sum_add_distrib, smul_add]

theorem isometryAverage_sub (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (u v : V) :
    isometryAverage C t (u - v) = isometryAverage C t u - isometryAverage C t v := by
  simp [isometryAverage, map_sub, sum_sub_distrib, smul_sub]

theorem isometryAverage_const_smul (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (a : ℝ) (v : V) :
    isometryAverage C t (a • v) = a • isometryAverage C t v := by
  unfold isometryAverage
  simp only [map_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem isometry_commute_apply {C D : V ≃ₗᵢ[ℝ] V} (h : Commute D C) (v : V) :
    D (C v) = C (D v) := by
  have he := congrArg (fun T : V ≃ₗᵢ[ℝ] V => T v) h.eq
  simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply] using he

/-- Actual commuting isometries commute with the finite averaging operator. -/
theorem isometryAverage_map_commute {C D : V ≃ₗᵢ[ℝ] V} (h : Commute D C) (t : ℕ) (v : V) :
    D (isometryAverage C t v) = isometryAverage C t (D v) := by
  unfold isometryAverage
  rw [map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact isometry_commute_apply (h.pow_right i) v

def symmetricAverage (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) : V :=
  isometryAverage C⁻¹ t (isometryAverage C t v)

def isometryBand (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) : V :=
  symmetricAverage C t v - symmetricAverage C (2 * t) v

theorem symmetricAverage_sub (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (u v : V) :
    symmetricAverage C t (u - v) = symmetricAverage C t u - symmetricAverage C t v := by
  simp only [symmetricAverage, isometryAverage_sub]

theorem smoothedIsometryGap_sub (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (u v : V) :
    smoothedIsometryGap C t (u - v) = smoothedIsometryGap C t u - smoothedIsometryGap C t v := by
  simp only [smoothedIsometryGap, isometryAverage_sub, map_sub]
  module

/-- The gap used in the actual q-energy bound is precisely a central
translation difference of the symmetric average. -/
theorem smoothedIsometryGap_eq (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) :
    smoothedIsometryGap C t v = symmetricAverage C t v - (C^t) (symmetricAverage C t v) := by
  have hc : Commute (C^t) C⁻¹ := ((Commute.refl C).pow_left t).inv_right
  unfold smoothedIsometryGap symmetricAverage
  rw [isometryAverage_sub, ← isometryAverage_map_commute hc t]

/-- The exact symmetric-average doubling formula, with all four summands. -/
theorem symmetricAverage_double (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    symmetricAverage C (2 * t) v = (1 / 4 : ℝ) •
      (symmetricAverage C t v + (C^t) (symmetricAverage C t v) +
        ((C⁻¹)^t) (symmetricAverage C t v) + symmetricAverage C t v) := by
  have hc : Commute (C^t) C⁻¹ := ((Commute.refl C).pow_left t).inv_right
  have hinv (w : V) : ((C⁻¹)^t) ((C^t) w) = w := by
    rw [inv_pow]
    exact (C^t).symm_apply_apply w
  unfold symmetricAverage
  rw [isometryAverage_double C⁻¹ ht, isometryAverage_double C ht,
    isometryAverage_const_smul, isometryAverage_add,
    ← isometryAverage_map_commute hc t]
  simp only [map_smul, map_add, hinv]
  module

/-- Actual triangular dyadic bands factor as a central translation applied
to the same smoothed gaps whose q-sum was proved above. -/
theorem isometryBand_eq_smoothedGap_difference (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    isometryBand C t v = (1 / 4 : ℝ) •
      (smoothedIsometryGap C t v - ((C⁻¹)^t) (smoothedIsometryGap C t v)) := by
  have hinv (w : V) : ((C⁻¹)^t) ((C^t) w) = w := by
    rw [inv_pow]
    exact (C^t).symm_apply_apply w
  unfold isometryBand
  rw [symmetricAverage_double C ht, smoothedIsometryGap_eq, map_sub, hinv]
  module

/-- A horizontal isometry commuting with the central generator commutes
with the actual finite smoothed central gap. -/
theorem smoothedIsometryGap_map_commute {C D : V ≃ₗᵢ[ℝ] V} (h : Commute D C) (t : ℕ) (v : V) :
    D (smoothedIsometryGap C t v) = smoothedIsometryGap C t (D v) := by
  unfold smoothedIsometryGap
  rw [isometryAverage_map_commute h.inv_right, map_sub,
    isometryAverage_map_commute h, isometry_commute_apply (h.pow_right t),
    isometryAverage_map_commute h]

#print axioms smoothedIsometryGap_eq
#print axioms symmetricAverage_double
#print axioms isometryBand_eq_smoothedGap_difference
#print axioms smoothedIsometryGap_map_commute

end
end RicciVerification.BanachVertical
