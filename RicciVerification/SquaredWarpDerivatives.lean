module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact real calculus for constant multiples of squared positive warps.
These identities normalize the actual varying-Berger Ricci formula; no
connection or curvature formula is assumed here. Calculus and field algebra
are reused from Mathlib at the manifest pin, Apache-2.0. -/

@[expose] public section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace RicciVerification.WarpCalculus
noncomputable section

def squareWeight (c : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ := c*(w s)^2

theorem squareWeight_deriv (c : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (s : ℝ) :
    deriv (squareWeight c w) s = 2*c*w s*deriv w s := by
  have hd := (((hw.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt.pow 2).const_mul c
  have hd' : HasDerivAt (squareWeight c w) (2*c*w s*deriv w s) s := by
    convert hd using 1 <;> first | rfl | (funext t; rfl) | (norm_num; ring)
  exact hd'.deriv

theorem squareWeight_half_log (c : ℝ) (hc : c ≠ 0) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (s : ℝ) (hws : w s ≠ 0) :
    deriv (squareWeight c w) s / (2*squareWeight c w s) = deriv w s / w s := by
  rw [squareWeight_deriv c hw]
  unfold squareWeight
  field_simp [hc, hws]
  <;> ring

theorem logDerivative_deriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (s : ℝ) (hws : w s ≠ 0) :
    deriv (fun t => deriv w t / w t) s =
      deriv (deriv w) s / w s - (deriv w s / w s)^2 := by
  have hw' : ContDiff ℝ ∞ (deriv w) := by simpa using hw.deriv'
  have hd := (((hw'.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt).div
    (((hw.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt) hws
  have hd' : HasDerivAt (fun t => deriv w t / w t)
      ((deriv (deriv w) s*w s - deriv w s*deriv w s)/(w s)^2) s := by
    simpa only [Pi.div_def] using hd
  rw [hd'.deriv]
  field_simp [hws]
  <;> ring

theorem squareWeight_half_log_deriv (c : ℝ) (hc : c ≠ 0) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w t ≠ 0) (s : ℝ) :
    deriv (fun t => deriv (squareWeight c w) t / (2*squareWeight c w t)) s =
      deriv (deriv w) s / w s - (deriv w s / w s)^2 := by
  have he : (fun t => deriv (squareWeight c w) t / (2*squareWeight c w t)) =
      fun t => deriv w t / w t := funext (fun t => squareWeight_half_log c hc hw t (hwp t))
  rw [he, logDerivative_deriv hw s (hwp s)]

theorem squareWeight_radial_identity (c : ℝ) (hc : c ≠ 0) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w t ≠ 0) (s : ℝ) :
    deriv (fun t => deriv (squareWeight c w) t / (2*squareWeight c w t)) s +
      (deriv (squareWeight c w) s / (2*squareWeight c w s))^2 =
        deriv (deriv w) s / w s := by
  rw [squareWeight_half_log_deriv c hc hw hwp,
    squareWeight_half_log c hc hw s (hwp s)]
  ring

theorem squareWeight_half_second_deriv (c : ℝ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (s : ℝ) :
    deriv (fun t => deriv (squareWeight c w) t / 2) s =
      c*((deriv w s)^2 + w s*deriv (deriv w) s) := by
  have he : (fun t => deriv (squareWeight c w) t / 2) =
      fun t => c*w t*deriv w t := by
    funext t
    rw [squareWeight_deriv c hw]
    ring
  rw [he]
  have hw' : ContDiff ℝ ∞ (deriv w) := by simpa using hw.deriv'
  have hd := ((((hw.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt).const_mul c).mul
    (((hw'.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt)
  have hd' : HasDerivAt (fun t => c*w t*deriv w t)
      (c*((deriv w s)^2 + w s*deriv (deriv w) s)) s := by
    convert hd using 1 <;> first | rfl | (funext t; rfl) | ring
  exact hd'.deriv

theorem squareWeight_half_second_normalized (c : ℝ) (hc : c ≠ 0) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (s : ℝ) (hws : w s ≠ 0) :
    deriv (fun t => deriv (squareWeight c w) t / 2) s / squareWeight c w s =
      deriv (deriv w) s / w s + (deriv w s / w s)^2 := by
  rw [squareWeight_half_second_deriv c hw]
  unfold squareWeight
  field_simp [hc, hws]
  <;> ring

#print axioms squareWeight_deriv
#print axioms squareWeight_half_log
#print axioms logDerivative_deriv
#print axioms squareWeight_half_log_deriv
#print axioms squareWeight_radial_identity
#print axioms squareWeight_half_second_deriv
#print axioms squareWeight_half_second_normalized

end
end RicciVerification.WarpCalculus
