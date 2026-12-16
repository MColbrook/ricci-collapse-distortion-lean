module

public import RicciVerification.SquaredWarpDerivatives
public import RicciVerification.CompactBaseGeometry
public import RicciVerification.CompactMeridianEntries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Normalize actual compact squared weights before using the independently
computed Ricci tensor. The constants are exactly 1/kappa and 1/(4*kappa^2).
Every derivative here is the derivative of the existing constructed weight.
No Ricci or distance conclusion is assumed. -/

@[expose] public section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.Compact
noncomputable section
open WarpCalculus

theorem cappedB_contDiff (S : ℝ) : ContDiff ℝ ∞ (cappedB S) :=
  paperB_contDiff.add contDiff_const

theorem meridianA_contDiff (S : ℝ) : ContDiff ℝ ∞ (meridianWarp paperA S) :=
  paperA_contDiff.comp (meridianRadius_contDiff S)

theorem meridianC_contDiff (S : ℝ) : ContDiff ℝ ∞ (meridianWarp (cappedB S) S) :=
  (cappedB_contDiff S).comp (meridianRadius_contDiff S)

theorem globalHorizontalWeight_eq_square (S : ℝ) :
    globalHorizontalWeight S = squareWeight ((κ S)⁻¹) (meridianWarp paperA S) := by
  funext s
  unfold globalHorizontalWeight squareWeight meridianWarp
  ring

theorem globalVerticalWeight_eq_square (S : ℝ) :
    globalVerticalWeight S = squareWeight ((4*(κ S)^2)⁻¹) (meridianWarp (cappedB S) S) := by
  funext s
  unfold globalVerticalWeight squareWeight meridianWarp cappedB
  ring

theorem globalHorizontalWeight_half_log {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (globalHorizontalWeight S) s / (2*globalHorizontalWeight S s) =
      deriv (meridianWarp paperA S) s / meridianWarp paperA S s := by
  rw [globalHorizontalWeight_eq_square]
  exact squareWeight_half_log _ (inv_ne_zero (κ_pos hS).ne')
    (meridianA_contDiff S) s (paperA_pos _).ne'

theorem globalVerticalWeight_half_log {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (globalVerticalWeight S) s / (2*globalVerticalWeight S s) =
      deriv (meridianWarp (cappedB S) S) s / meridianWarp (cappedB S) S s := by
  rw [globalVerticalWeight_eq_square]
  exact squareWeight_half_log _ (inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (κ_pos hS).ne')) )
    (meridianC_contDiff S) s (cappedB_pos hS _).ne'

theorem globalHorizontalWeight_log_curvature {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (fun t => deriv (globalHorizontalWeight S) t / (2*globalHorizontalWeight S t)) s +
      (deriv (globalHorizontalWeight S) s / (2*globalHorizontalWeight S s))^2 =
        deriv (deriv (meridianWarp paperA S)) s / meridianWarp paperA S s := by
  rw [globalHorizontalWeight_eq_square]
  exact squareWeight_radial_identity _ (inv_ne_zero (κ_pos hS).ne')
    (meridianA_contDiff S) (fun _ => (paperA_pos _).ne') s

theorem globalVerticalWeight_log_curvature {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (fun t => deriv (globalVerticalWeight S) t / (2*globalVerticalWeight S t)) s +
      (deriv (globalVerticalWeight S) s / (2*globalVerticalWeight S s))^2 =
        deriv (deriv (meridianWarp (cappedB S) S)) s / meridianWarp (cappedB S) S s := by
  rw [globalVerticalWeight_eq_square]
  exact squareWeight_radial_identity _ (inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (κ_pos hS).ne')) )
    (meridianC_contDiff S) (fun _ => (cappedB_pos hS _).ne') s

theorem globalHorizontalWeight_second_normalized {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (fun t => deriv (globalHorizontalWeight S) t / 2) s / globalHorizontalWeight S s =
      deriv (deriv (meridianWarp paperA S)) s / meridianWarp paperA S s +
        (deriv (meridianWarp paperA S) s / meridianWarp paperA S s)^2 := by
  rw [globalHorizontalWeight_eq_square]
  exact squareWeight_half_second_normalized _ (inv_ne_zero (κ_pos hS).ne')
    (meridianA_contDiff S) s (paperA_pos _).ne'

theorem globalVerticalWeight_second_normalized {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (fun t => deriv (globalVerticalWeight S) t / 2) s / globalVerticalWeight S s =
      deriv (deriv (meridianWarp (cappedB S) S)) s / meridianWarp (cappedB S) S s +
        (deriv (meridianWarp (cappedB S) S) s / meridianWarp (cappedB S) S s)^2 := by
  rw [globalVerticalWeight_eq_square]
  exact squareWeight_half_second_normalized _ (inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (κ_pos hS).ne')) )
    (meridianC_contDiff S) s (cappedB_pos hS _).ne'

#print axioms globalHorizontalWeight_eq_square
#print axioms globalVerticalWeight_eq_square
#print axioms globalHorizontalWeight_half_log
#print axioms globalVerticalWeight_half_log
#print axioms globalHorizontalWeight_log_curvature
#print axioms globalVerticalWeight_log_curvature
#print axioms globalHorizontalWeight_second_normalized
#print axioms globalVerticalWeight_second_normalized

end
end RicciVerification.Compact
