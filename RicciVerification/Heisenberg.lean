module

public import RicciVerification.Definitions

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Concrete Heisenberg algebra used in the paper

The coordinates and multiplication below are those in Section 2 of
`ricci-collapse-and-distortion.tex`: `(x,y,z)(x',y',z')` has central
coordinate `z + z' + sum_i x_i y'_i`.  This is the nonsymmetric coordinate
convention of the source, rather than its later symmetric `z0` coordinates.

These are algebraic facts only.  They do not construct the Riemannian
metric, identify its Ricci tensor, or prove the paper's distance estimates.

The finite-sum algebra and the `ring` proof-producing tactic are reused
from Mathlib (Apache-2.0).  The project manifest records the exact revision.
-/

@[expose] public section

open scoped BigOperators

namespace RicciVerification

theorem heisenbergMul_assoc {m : ℕ} (g h k : HeisenbergPoint m) :
    heisenbergMul (heisenbergMul g h) k =
      heisenbergMul g (heisenbergMul h k) := by
  apply HeisenbergPoint.ext
  · funext i
    simp only [heisenbergMul]
    ring
  · funext i
    simp only [heisenbergMul]
    ring
  · simp only [heisenbergMul, add_mul, mul_add, Finset.sum_add_distrib]
    ring

theorem heisenbergIdentity_mul {m : ℕ} (g : HeisenbergPoint m) :
    heisenbergMul (heisenbergIdentity m) g = g := by
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergMul, heisenbergIdentity]
  · funext i
    simp [heisenbergMul, heisenbergIdentity]
  · simp [heisenbergMul, heisenbergIdentity]

theorem heisenbergMul_identity {m : ℕ} (g : HeisenbergPoint m) :
    heisenbergMul g (heisenbergIdentity m) = g := by
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergMul, heisenbergIdentity]
  · funext i
    simp [heisenbergMul, heisenbergIdentity]
  · simp [heisenbergMul, heisenbergIdentity]

theorem heisenbergInv_mul {m : ℕ} (g : HeisenbergPoint m) :
    heisenbergMul (heisenbergInv g) g = heisenbergIdentity m := by
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergMul, heisenbergInv, heisenbergIdentity]
  · funext i
    simp [heisenbergMul, heisenbergInv, heisenbergIdentity]
  · simp only [heisenbergMul, heisenbergInv, heisenbergIdentity,
      neg_mul, Finset.sum_neg_distrib]
    ring

theorem heisenbergMul_inv {m : ℕ} (g : HeisenbergPoint m) :
    heisenbergMul g (heisenbergInv g) = heisenbergIdentity m := by
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergMul, heisenbergInv, heisenbergIdentity]
  · funext i
    simp [heisenbergMul, heisenbergInv, heisenbergIdentity]
  · simp only [heisenbergMul, heisenbergInv, heisenbergIdentity,
      mul_neg, Finset.sum_neg_distrib]
    ring

theorem heisenberg_scaled_pairing {m : ℕ} (t : ℝ) (x y : Fin m → ℝ) :
    (∑ i, (t * x i) * (t * y i)) = t ^ 2 * ∑ i, x i * y i := by
  calc
    (∑ i, (t * x i) * (t * y i)) = ∑ i, t ^ 2 * (x i * y i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = t ^ 2 * ∑ i, x i * y i := by rw [Finset.mul_sum]

/-- In particular, the integer-scale maps `D_n` in the paper are homomorphisms. -/
theorem heisenbergDilation_mul {m : ℕ} (t : ℝ) (g h : HeisenbergPoint m) :
    heisenbergDilation t (heisenbergMul g h) =
      heisenbergMul (heisenbergDilation t g) (heisenbergDilation t h) := by
  apply HeisenbergPoint.ext
  · funext i
    simp only [heisenbergDilation, heisenbergMul]
    ring
  · funext i
    simp only [heisenbergDilation, heisenbergMul]
    ring
  · simp only [heisenbergDilation, heisenbergMul]
    rw [heisenberg_scaled_pairing]
    ring

theorem heisenbergDilation_identity {m : ℕ} (t : ℝ) :
    heisenbergDilation t (heisenbergIdentity m) = heisenbergIdentity m := by
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergDilation, heisenbergIdentity]
  · funext i
    simp [heisenbergDilation, heisenbergIdentity]
  · simp [heisenbergDilation, heisenbergIdentity]

theorem heisenberg_single_pairing {m : ℕ} (j : Fin m) (u v : ℝ) :
    (∑ i : Fin m, (if i = j then u else 0) * (if i = j then v else 0)) =
      u * v := by
  classical
  have hterm (i : Fin m) :
      (if i = j then u else 0) * (if i = j then v else 0) =
        (if i = j then u * v else 0) := by
    split_ifs <;> simp_all
  simp_rw [hterm]
  simp

/-- A rectangle of horizontal sides `u,v` produces central displacement `u*v`. -/
theorem heisenberg_rectangle_commutator {m : ℕ} (j : Fin m) (u v : ℝ) :
    heisenbergCommutator (heisenbergX j u) (heisenbergY j v) =
      heisenbergZ m (u * v) := by
  classical
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergCommutator, heisenbergMul, heisenbergInv,
      heisenbergX, heisenbergY, heisenbergZ]
  · funext i
    simp [heisenbergCommutator, heisenbergMul, heisenbergInv,
      heisenbergX, heisenbergY, heisenbergZ]
  · simp [heisenbergCommutator, heisenbergMul, heisenbergInv,
      heisenbergX, heisenbergY, heisenbergZ, heisenberg_single_pairing]

/-- The square case stated in the introduction, with no restriction on scale. -/
theorem heisenberg_square_commutator {m : ℕ} (j : Fin m) (u : ℝ) :
    heisenbergCommutator (heisenbergX j u) (heisenbergY j u) =
      heisenbergZ m (u ^ 2) := by
  simpa only [pow_two] using heisenberg_rectangle_commutator j u u

end RicciVerification
