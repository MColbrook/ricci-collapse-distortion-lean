module

public import RicciVerification.BanachVerticalPotential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module

/-! A genuine discrete averaging square-function substitute. Dyadic means
of an actual linear isometry obey a uniform q-gap sum by telescoping the
proved midpoint potential. Backward means are actual contractions. For
lp-valued source functions the potential is derived from the exact source
unit-sphere modulus; no Poisson or spectral conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def isometryAverage (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) : V :=
  (t : ℝ)⁻¹ • ∑ i ∈ range t, (C^i) v

@[simp] theorem isometryAverage_one (C : V ≃ₗᵢ[ℝ] V) (v : V) :
    isometryAverage C 1 v = v := by simp [isometryAverage]

theorem isometryAverage_double (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    isometryAverage C (2 * t) v = (1 / 2 : ℝ) •
      (isometryAverage C t v + (C^t) (isometryAverage C t v)) := by
  have hcoef : ((2 * t : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) * (t : ℝ)⁻¹ := by
    push_cast
    field_simp
  have hsum : (∑ i ∈ range (2 * t), (C^i) v) =
      (∑ i ∈ range t, (C^i) v) + (C^t) (∑ i ∈ range t, (C^i) v) := by
    rw [show 2 * t = t + t by omega, sum_range_add, map_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  unfold isometryAverage
  rw [hcoef, hsum]
  simp only [map_smul]
  module

/-- An actual finite average of isometry powers is a contraction. -/
theorem norm_isometryAverage_le (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    ‖isometryAverage C t v‖ ≤ ‖v‖ := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hsum : ‖∑ i ∈ range t, (C^i) v‖ ≤ (t : ℝ) * ‖v‖ := by
    have hs := norm_sum_le (range t) (fun i => (C^i) v)
    simpa only [LinearIsometryEquiv.norm_map, sum_const, card_range, nsmul_eq_mul] using hs
  unfold isometryAverage
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htR.le)]
  calc
    _ ≤ (t : ℝ)⁻¹ * ((t : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr htR.le)
    _ = ‖v‖ := by field_simp

/-- Every dyadic averaging step pays for the actual long-translation gap
of its previous average. -/
theorem isometry_average_power_gain {q c : ℝ} (hmid : HasMidpointPowerGain V q c)
    (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    ‖isometryAverage C (2 * t) v‖^q + c *
      ‖isometryAverage C t v - (C^t) (isometryAverage C t v)‖^q ≤
        ‖isometryAverage C t v‖^q := by
  have hg := hmid (isometryAverage C t v) ((C^t) (isometryAverage C t v))
  have hn : ‖isometryAverage C (2 * t) v‖ =
      ‖isometryAverage C t v + (C^t) (isometryAverage C t v)‖ / 2 := by
    rw [isometryAverage_double C ht v, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  rw [← hn, (C^t).norm_map] at hg
  linarith

/-- A uniform finite-horizon q-gap sum for actual dyadic isometry averages. -/
theorem dyadic_isometry_gap_bound {q c : ℝ} (hmid : HasMidpointPowerGain V q c)
    (C : V ≃ₗᵢ[ℝ] V) (v : V) (N : ℕ) :
    ‖isometryAverage C (2^N) v‖^q + c *
      (∑ j ∈ range N, ‖isometryAverage C (2^j) v - (C^(2^j)) (isometryAverage C (2^j) v)‖^q) ≤
        ‖v‖^q := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ht : 0 < (2 : ℕ)^N := by positivity
    have hs := isometry_average_power_gain hmid C ht v
    have hpow : (2 : ℕ)^(N + 1) = 2 * 2^N := by rw [pow_succ]; omega
    rw [← hpow] at hs
    rw [sum_range_succ]
    linarith

def smoothedIsometryGap (C : V ≃ₗᵢ[ℝ] V) (t : ℕ) (v : V) : V :=
  isometryAverage C⁻¹ t (isometryAverage C t v - (C^t) (isometryAverage C t v))

theorem norm_smoothedIsometryGap_le (C : V ≃ₗᵢ[ℝ] V) {t : ℕ} (ht : 0 < t) (v : V) :
    ‖smoothedIsometryGap C t v‖ ≤
      ‖isometryAverage C t v - (C^t) (isometryAverage C t v)‖ :=
  norm_isometryAverage_le C⁻¹ ht _

/-- The actual smoothed central gaps have uniformly bounded q-energy.
This is the discrete analytic input used with the Heisenberg commutators. -/
theorem dyadic_smoothed_gap_bound {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hmid : HasMidpointPowerGain V q c) (C : V ≃ₗᵢ[ℝ] V) (v : V) (N : ℕ) :
    c * (∑ j ∈ range N, ‖smoothedIsometryGap C (2^j) v‖^q) ≤ ‖v‖^q := by
  have hs : (∑ j ∈ range N, ‖smoothedIsometryGap C (2^j) v‖^q) ≤
      ∑ j ∈ range N, ‖isometryAverage C (2^j) v - (C^(2^j)) (isometryAverage C (2^j) v)‖^q := by
    apply sum_le_sum
    intro j hj
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_smoothedIsometryGap_le C (by positivity) v) hq
  have hmul := mul_le_mul_of_nonneg_left hs hc
  have htotal := dyadic_isometry_gap_bound hmid C v N
  have hnonneg : 0 ≤ ‖isometryAverage C (2^N) v‖^q := Real.rpow_nonneg (norm_nonneg _) q
  linarith

/-- Full source-modulus specialization for the actual arbitrary Banach lp
space, every linear isometry on it, and every finite horizon. -/
theorem source_lp_dyadic_smoothed_gap_bound {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (C : lp (fun _ : I => E) (ENNReal.ofReal q) ≃ₗᵢ[ℝ] lp (fun _ : I => E) (ENNReal.ofReal q))
    (v : lp (fun _ : I => E) (ENNReal.ofReal q)) (N : ℕ) :
    powerConvexityConstant q κ *
      (∑ j ∈ range N, ‖smoothedIsometryGap C (2^j) v‖^q) ≤ ‖v‖^q := by
  exact dyadic_smoothed_gap_bound (by linarith) (powerConvexityConstant_pos hκ).le
    (source_midpointPowerGain_lp hq hκ h) C v N

#print axioms isometryAverage_double
#print axioms norm_isometryAverage_le
#print axioms dyadic_isometry_gap_bound
#print axioms dyadic_smoothed_gap_bound
#print axioms source_lp_dyadic_smoothed_gap_bound

end
end RicciVerification.BanachVertical
