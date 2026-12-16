module

public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Algebra for the genuine Berger connection calculation

`correction c eta Phi` is the symmetric endomorphism-valued one-form
`c * (eta(Y) Phi(X) + eta(X) Phi(Y))`. These are algebraic identities
only; the following connection module identifies this correction with
the actual Levi-Civita connection using metric compatibility and torsion.
-/

@[expose] public section

namespace RicciVerification.Berger

noncomputable section

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsNormableSpace ℝ E]

def pair (A B : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (eta : E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  A • h + (B - A) • eta.smulRight eta

@[simp] theorem pair_apply (A B : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (eta : E →L[ℝ] ℝ) (u v : E) :
    pair A B h eta u v = A * h u v + (B - A) * (eta u * eta v) := by
  rfl

def correction (c : ℝ) (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E) :
    E →L[ℝ] E →L[ℝ] E :=
  c • (eta.smulRight Phi + (eta.smulRight Phi).flip)

@[simp] theorem correction_apply (c : ℝ) (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E)
    (u v : E) :
    correction c eta Phi u v = c • (eta u • Phi v + eta v • Phi u) := rfl

theorem correction_symmetric (c : ℝ) (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E)
    (u v : E) : correction c eta Phi u v = correction c eta Phi v u := by
  simp only [correction_apply, add_comm]

theorem eta_correction (c : ℝ) (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E)
    (hPhi : ∀ u, eta (Phi u) = 0) (u v : E) :
    eta (correction c eta Phi u v) = 0 := by
  simp only [correction_apply, map_smul, map_add, hPhi, smul_zero, add_zero]

/-- The symmetric metric contribution of the connection correction. -/
theorem pair_correction (A B c : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E)
    (hSym : ∀ u v, h u v = h v u)
    (hSkew : ∀ u v, h (Phi u) v = -h u (Phi v))
    (hEta : ∀ u, eta (Phi u) = 0) (x y z : E) :
    pair A B h eta (correction c eta Phi y x) z +
        pair A B h eta y (correction c eta Phi z x) =
      A * c * (eta y * h (Phi x) z + eta z * h (Phi x) y) := by
  rw [pair_apply, pair_apply, eta_correction c eta Phi hEta,
    eta_correction c eta Phi hEta]
  simp only [mul_zero, zero_mul, add_zero, correction_apply, map_smul, map_add,
    add_apply, smul_apply, smul_eq_mul]
  rw [hSkew y z, hSym y (Phi x)]
  ring

/-- The derivative of the actual metric pairing agrees with the proposed
connection, once the round metric and contact-form derivatives are inserted. -/
theorem pair_derivative_compatible {A B : ℝ} (hA : A ≠ 0)
    (h : E →L[ℝ] E →L[ℝ] ℝ) (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E)
    (hSym : ∀ u v, h u v = h v u)
    (hSkew : ∀ u v, h (Phi u) v = -h u (Phi v))
    (hEta : ∀ u, eta (Phi u) = 0) (x y z dy dz : E) :
    A * (h dy z + h y dz) +
        (B - A) * ((h (Phi x) y + eta dy) * eta z +
          eta y * (h (Phi x) z + eta dz)) =
      pair A B h eta (dy + correction (B / A - 1) eta Phi y x) z +
        pair A B h eta y (dz + correction (B / A - 1) eta Phi z x) := by
  have hc := pair_correction A B (B / A - 1) h eta Phi hSym hSkew hEta x y z
  have ha : A * (B / A - 1) = B - A := by field_simp
  rw [ha] at hc
  calc
    _ = pair A B h eta dy z + pair A B h eta y dz +
        (B - A) * (eta y * h (Phi x) z + eta z * h (Phi x) y) := by
          simp only [pair_apply]
          ring
    _ = pair A B h eta dy z + pair A B h eta y dz +
        (pair A B h eta (correction (B / A - 1) eta Phi y x) z +
          pair A B h eta y (correction (B / A - 1) eta Phi z x)) := by rw [hc]
    _ = _ := by simp only [map_add, add_apply]; ring

/-- The covariant derivative of the correction, after the actual contact
and almost-complex derivative identities have been substituted. -/
def correctionDerivative (c : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E) (V x u v : E) : E :=
  c • (h (Phi x) u • Phi v + eta u • (eta v • x - h x v • V) +
    h (Phi x) v • Phi u + eta v • (eta u • x - h x u • V))

theorem correction_compose_difference (c : ℝ) (eta : E →L[ℝ] ℝ)
    (Phi : E →L[ℝ] E) (V : E)
    (hEta : ∀ u, eta (Phi u) = 0)
    (hSq : ∀ u, Phi (Phi u) = -u + eta u • V) (x y z : E) :
    correction c eta Phi (correction c eta Phi z y) x -
        correction c eta Phi (correction c eta Phi z x) y =
      (c * c * eta z) • (eta y • x - eta x • y) := by
  simp only [correction_apply, map_smul, map_add, hEta, hSq,
    add_apply, smul_apply, smul_zero, add_zero, zero_smul, zero_add]
  module

/-- The exact correction in the curvature convention
`R(X,Y)Z = ∇X ∇Y Z - ∇Y ∇X Z - ∇[X,Y] Z`. -/
theorem correction_curvature (c : ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (eta : E →L[ℝ] ℝ) (Phi : E →L[ℝ] E) (V : E)
    (hSym : ∀ u v, h u v = h v u)
    (hSkew : ∀ u v, h (Phi u) v = -h u (Phi v))
    (hEta : ∀ u, eta (Phi u) = 0)
    (hSq : ∀ u, Phi (Phi u) = -u + eta u • V) (x y z : E) :
    correctionDerivative c h eta Phi V x z y -
        correctionDerivative c h eta Phi V y z x +
        (correction c eta Phi (correction c eta Phi z y) x -
          correction c eta Phi (correction c eta Phi z x) y) =
      c • (h (Phi x) z • Phi y - h (Phi y) z • Phi x +
        (2 * h (Phi x) y) • Phi z +
        ((2 + c) * eta z) • (eta y • x - eta x • y) +
        (-(eta y) * h x z + eta x * h y z) • V) := by
  rw [correction_compose_difference c eta Phi V hEta hSq]
  have hxy : h (Phi y) x = -h (Phi x) y := by
    rw [hSkew y x, hSym y (Phi x)]
  simp only [correctionDerivative, hxy, hSym y x]
  module

end
end RicciVerification.Berger
