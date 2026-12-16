module

public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pure trace algebra for the Berger sphere curvature calculation. This file
does not identify any connection or curvature of a metric. The geometric
application must establish the displayed curvature formula for its actual
Levi-Civita connection. Mathlib's rank-one trace and orthonormal-basis trace
proofs are reused under Apache-2.0 (Mathlib contributors; trace inner-product
formulation by Iván Renison).
-/

@[expose] public section

open scoped BigOperators

namespace RicciVerification.BergerTrace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def pair (u : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap

@[simp] theorem pair_apply (u v : E) : pair u v = inner ℝ u v := rfl

/-- The endomorphism `w ↦ R(w,u)v` for the stated Berger curvature expression. -/
def curvatureEnd (V : E) (J : E →ₗ[ℝ] E) (c : ℝ) (u v : E) : E →ₗ[ℝ] E :=
  inner ℝ u v • LinearMap.id - (pair v).smulRight u + c •
    (((pair v).comp J).smulRight (J u) - inner ℝ (J u) v • J +
      (2 : ℝ) • ((pair u).comp J).smulRight (J v) +
      ((2 + c) * inner ℝ V v) •
        (inner ℝ V u • LinearMap.id - (pair V).smulRight u) +
      (-(inner ℝ V u) • pair v + inner ℝ u v • pair V).smulRight V)

theorem curvatureEnd_apply (V : E) (J : E →ₗ[ℝ] E) (c : ℝ) (u v w : E) :
    curvatureEnd V J c u v w =
      inner ℝ u v • w - inner ℝ w v • u + c •
        (inner ℝ (J w) v • J u - inner ℝ (J u) v • J w +
          (2 * inner ℝ (J w) u) • J v +
          ((2 + c) * inner ℝ V v) •
            (inner ℝ V u • w - inner ℝ V w • u) +
          (-(inner ℝ V u) * inner ℝ w v +
            inner ℝ u v * inner ℝ V w) • V) := by
  simp [curvatureEnd, real_inner_comm, smul_smul, mul_assoc]

theorem trace_skew_eq_zero (J : E →ₗ[ℝ] E)
    (hJ : ∀ x y, inner ℝ (J x) y = -inner ℝ x (J y)) :
    LinearMap.trace ℝ E J = 0 := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner J b]
  apply Finset.sum_eq_zero
  intro i _
  have h := hJ (b i) (b i)
  have hc := real_inner_comm (J (b i)) (b i)
  linarith

/-- Exact Ricci contraction in real dimension `finrank ℝ E`.
Only algebraic Hopf identities are hypotheses; no geometric Ricci conclusion
is assumed. -/
theorem trace_curvatureEnd (V : E) (J : E →ₗ[ℝ] E) (c : ℝ)
    (hV : inner ℝ V V = 1)
    (hJ : ∀ x y, inner ℝ (J x) y = -inner ℝ x (J y))
    (hJ2 : ∀ x, J (J x) = -x + inner ℝ V x • V) (u v : E) :
    LinearMap.trace ℝ E (curvatureEnd V J c u v) =
      ((Module.finrank ℝ E : ℝ) - 1 - 2 * c) * inner ℝ u v +
        c * (2 + (2 + c) * ((Module.finrank ℝ E : ℝ) - 1)) *
          inner ℝ V u * inner ℝ V v := by
  have htrace := trace_skew_eq_zero J hJ
  have hu : inner ℝ v (J (J u)) =
      -inner ℝ u v + inner ℝ V u * inner ℝ V v := by
    rw [hJ2]
    simp only [inner_add_right, inner_neg_right, inner_smul_right]
    rw [real_inner_comm v u, real_inner_comm v V]
  have hv : inner ℝ u (J (J v)) =
      -inner ℝ u v + inner ℝ V u * inner ℝ V v := by
    rw [hJ2]
    simp only [inner_add_right, inner_neg_right, inner_smul_right]
    rw [real_inner_comm u V, mul_comm (inner ℝ V v)]
  simp only [curvatureEnd, map_add, map_sub, map_smul,
    LinearMap.trace_smulRight, LinearMap.trace_id, LinearMap.comp_apply,
    pair_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    htrace, hu, hv, hV]
  rw [real_inner_comm v u, real_inner_comm v V]
  ring

end
end RicciVerification.BergerTrace
