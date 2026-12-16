module

public import RicciVerification.CompactMetricCoordinates
public import RicciVerification.CompactDerivativeBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact sine-meridian chain rules for the compact construction. The radius
is the actual radius in the proved compact pullback metric. The generic
chain rules are scalar calculus, not assumed curvature formulas. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Compact
noncomputable section

theorem meridianRadius_hasDerivAt {S : ℝ} (hS : S ≠ 0) (s : ℝ) :
    HasDerivAt (meridianRadius S) (Real.cos (θ S s)) s := by
  have h := (((hasDerivAt_id s).const_mul S⁻¹).sin).const_mul S
  convert h using 1
  · funext t
    rfl
  · dsimp [θ]
    simp only [id_eq, mul_one]
    field_simp [hS]

theorem meridianRadius_deriv {S : ℝ} (hS : S ≠ 0) (s : ℝ) :
    deriv (meridianRadius S) s = Real.cos (θ S s) := (meridianRadius_hasDerivAt hS s).deriv

theorem meridianCos_hasDerivAt (S s : ℝ) :
    HasDerivAt (fun t => Real.cos (θ S t)) (-Real.sin (θ S s) / S) s := by
  simpa only [θ, id_eq, mul_one, neg_mul, div_eq_mul_inv, mul_comm] using
    ((hasDerivAt_id s).const_mul S⁻¹).cos

theorem meridianRadius_secondDeriv {S : ℝ} (hS : S ≠ 0) (s : ℝ) :
    deriv (deriv (meridianRadius S)) s = -meridianRadius S s / S^2 := by
  rw [show deriv (meridianRadius S) = (fun t => Real.cos (θ S t)) from
    funext (meridianRadius_deriv hS), (meridianCos_hasDerivAt S s).deriv]
  unfold meridianRadius
  field_simp [hS]

theorem meridianRadius_cos_square {S : ℝ} (hS : S ≠ 0) (s : ℝ) :
    (Real.cos (θ S s))^2 = 1 - (meridianRadius S s)^2 / S^2 := by
  have h := Real.sin_sq_add_cos_sq (θ S s)
  unfold meridianRadius
  field_simp [hS]
  nlinarith

def meridianWarp (w : ℝ → ℝ) (S s : ℝ) : ℝ := w (meridianRadius S s)

theorem meridianWarp_hasDerivAt {w : ℝ → ℝ} {S : ℝ} (hS : S ≠ 0)
    (hw : ∀ t, HasDerivAt w (deriv w t) t) (s : ℝ) :
    HasDerivAt (meridianWarp w S)
      (deriv w (meridianRadius S s) * Real.cos (θ S s)) s := by
  exact (hw (meridianRadius S s)).comp s (meridianRadius_hasDerivAt hS s)

theorem meridianWarp_deriv {w : ℝ → ℝ} {S : ℝ} (hS : S ≠ 0)
    (hw : ∀ t, HasDerivAt w (deriv w t) t) (s : ℝ) :
    deriv (meridianWarp w S) s = deriv w (meridianRadius S s) * Real.cos (θ S s) :=
  (meridianWarp_hasDerivAt hS hw s).deriv

theorem meridianWarp_secondDeriv {w : ℝ → ℝ} {S : ℝ} (hS : S ≠ 0)
    (hw : ∀ t, HasDerivAt w (deriv w t) t)
    (hw2 : ∀ t, HasDerivAt (deriv w) (deriv (deriv w) t) t) (s : ℝ) :
    deriv (deriv (meridianWarp w S)) s =
      (Real.cos (θ S s))^2 * deriv (deriv w) (meridianRadius S s) -
        (meridianRadius S s / S^2) * deriv w (meridianRadius S s) := by
  rw [show deriv (meridianWarp w S) =
      (fun t => deriv w (meridianRadius S t) * Real.cos (θ S t)) from
    funext (meridianWarp_deriv hS hw)]
  have h := ((hw2 (meridianRadius S s)).comp s (meridianRadius_hasDerivAt hS s)).mul
    (meridianCos_hasDerivAt S s)
  have hd : deriv (fun t => deriv w (meridianRadius S t) * Real.cos (θ S t)) s =
      deriv (deriv w) (meridianRadius S s) * Real.cos (θ S s) * Real.cos (θ S s) +
        deriv w (meridianRadius S s) * (-Real.sin (θ S s) / S) := by
    simpa only [Function.comp_def, Pi.mul_def] using h.deriv
  rw [hd]
  unfold meridianRadius
  field_simp [hS]
  ring

theorem meridianWarp_secondDeriv_ratio {w : ℝ → ℝ} {S : ℝ} (hS : S ≠ 0)
    (hw : ∀ t, HasDerivAt w (deriv w t) t)
    (hw2 : ∀ t, HasDerivAt (deriv w) (deriv (deriv w) t) t) (s : ℝ) :
    deriv (deriv (meridianWarp w S)) s / meridianWarp w S s =
      (Real.cos (θ S s))^2 * (deriv (deriv w) (meridianRadius S s) / w (meridianRadius S s)) -
        (meridianRadius S s / S^2) * (deriv w (meridianRadius S s) / w (meridianRadius S s)) := by
  rw [meridianWarp_secondDeriv hS hw hw2]
  unfold meridianWarp
  ring

end
end RicciVerification.Compact
