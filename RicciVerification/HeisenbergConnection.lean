module

public import RicciVerification.HeisenbergConnectionAlgebra
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Actual Levi-Civita connection in an unnormalised Heisenberg frame.

The conclusion is about Mathlib's Levi-Civita connection of the installed
Riemannian metric. The hypotheses are actual frame pairings, directional
derivatives and differential Lie brackets, not presumed connection values.
They still must be instantiated for the paper's constructed metric.

The proof reuses the actual Levi-Civita inner-product formula of Patrick
Massot, Michael Rothgang and Heather Macbeth, Apache-2.0, Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`,
`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean`.
This conditional bridge does not by itself prove a paper curvature claim.
-/

@[expose] public section

open Bundle VectorField
open scoped Manifold ContDiff

namespace RicciVerification.WarpedHeisenberg

noncomputable section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {m : ℕ}

/-- The Koszul formula determines the actual connection for every pair
of fields with constant coefficients in the indicated moving frame. -/
theorem leviCivitaConnection_frame
    (frame : ∀ p : M, Coeff m ≃ₗ[ℝ] TangentSpace I p)
    (a ap b bp : M → ℝ) (x : M)
    (hfield : ∀ u : Coeff m,
      MDifferentiableAt I I.tangent
        (fun p ↦ (⟨p, frame p u⟩ : TangentBundle I M)) x)
    (hmetric : ∀ p : M, ∀ u v : Coeff m,
      inner ℝ (frame p u) (frame p v) = metric (a p) (b p) u v)
    (hderiv : ∀ u v w : Coeff m,
      mvfderiv I (fun p ↦ inner ℝ (frame p u) (frame p v)) x (frame x w) =
        metricDerivative (a x) (ap x) (b x) (bp x) w u v)
    (hbracket : ∀ u v : Coeff m,
      mlieBracket I (fun p ↦ frame p u) (fun p ↦ frame p v) x =
        frame x (bracket u v))
    (ha : a x ≠ 0) (hb : b x ≠ 0) (u v : Coeff m) :
    CovariantDerivative.leviCivitaConnection I M (fun p ↦ frame p v) x (frame x u) =
      frame x (gamma (a x) (ap x) (b x) (bp x) u v) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨w, rfl⟩ := (frame x).surjective z
  have hinnerBracket (c d e : Coeff m) :
      inner ℝ (frame x c)
        (mlieBracket I (fun p ↦ frame p d) (fun p ↦ frame p e) x) =
          metric (a x) (b x) (bracket d e) c := by
    rw [hbracket d e, real_inner_comm, hmetric]
  have hk := CovariantDerivative.leviCivitaConnection_apply_inner
    (I := I) (hfield u) (hfield v) (hfield w)
  simp only [hderiv v w u, hderiv w u v, hderiv u v w,
    hinnerBracket v u w, hinnerBracket w v u, hinnerBracket u w v,
    metric_bracket_swap (a x) (b x) u v w,
    metric_bracket_swap (a x) (b x) v w u] at hk
  have hg := two_metric_gamma_eq_koszul ha hb (ap x) (bp x) u v w
  have heq :
      2 * inner ℝ
        (CovariantDerivative.leviCivitaConnection I M (fun p ↦ frame p v) x (frame x u))
        (frame x w) =
      2 * inner ℝ (frame x (gamma (a x) (ap x) (b x) (bp x) u v)) (frame x w) := by
    rw [hmetric x]
    unfold koszul at hg
    linarith
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) heq

end
end RicciVerification.WarpedHeisenberg

#print axioms RicciVerification.WarpedHeisenberg.two_metric_gamma_eq_koszul
#print axioms RicciVerification.WarpedHeisenberg.leviCivitaConnection_frame
