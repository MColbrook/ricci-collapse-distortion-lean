module

public import RicciVerification.BergerConnectionAlgebra
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Metric and torsion bridge for the actual Berger connection

The hypotheses below are first derivative identities of the metric and
contact form. The actual Hopf application proves them using the canonical
round connection. No curvature or Ricci identity is a hypothesis.
-/

@[expose] public section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Berger

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

theorem isLeviCivitaConnection_add_contactForm
    {A B : ℝ} (hA : A ≠ 0)
    (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (hTorsion : cov.torsion = 0)
    (h : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (eta : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Phi : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (hSym : ∀ x u v, h x u v = h x v u)
    (hSkew : ∀ x u v, h x (Phi x u) v = -h x u (Phi x v))
    (hEta : ∀ x u, eta x (Phi x u) = 0)
    (hMetric : ∀ x u v, inner ℝ u v = pair A B (h x) (eta x) u v)
    (hDerivative : ∀ {Y Z : (x : M) → TangentSpace I x} {x : M},
      MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x →
      MDifferentiableAt I I.tangent (fun y => (⟨y, Z y⟩ : TangentBundle I M)) x →
      ∀ u : TangentSpace I x,
        mvfderiv I (fun y => inner ℝ (Y y) (Z y)) x u =
          A * (h x (cov Y x u) (Z x) + h x (Y x) (cov Z x u)) +
            (B - A) * ((h x (Phi x u) (Y x) + eta x (cov Y x u)) * eta x (Z x) +
              eta x (Y x) * (h x (Phi x u) (Z x) + eta x (cov Z x u)))) :
    (cov.addOneForm (fun x => correction (B / A - 1) (eta x) (Phi x))).IsLeviCivitaConnection := by
  refine ⟨?_, ?_⟩
  · rw [CovariantDerivative.isMetricCompatible_iff]
    intro x X Y Z hX hY hZ
    change mvfderiv I (fun y => inner ℝ (Y y) (Z y)) x (X x) =
      inner ℝ ((cov.addOneForm (fun x => correction (B / A - 1) (eta x) (Phi x))) Y x (X x))
        (Z x) + inner ℝ (Y x)
          ((cov.addOneForm (fun x => correction (B / A - 1) (eta x) (Phi x))) Z x (X x))
    rw [hDerivative hY hZ (X x), hMetric x, hMetric x]
    change _ = pair A B (h x) (eta x)
        (cov Y x (X x) + correction (B / A - 1) (eta x) (Phi x) (Y x) (X x)) (Z x) +
      pair A B (h x) (eta x) (Y x)
        (cov Z x (X x) + correction (B / A - 1) (eta x) (Phi x) (Z x) (X x))
    exact pair_derivative_compatible hA (h x) (eta x) (Phi x)
      (hSym x) (hSkew x) (hEta x) (X x) (Y x) (Z x) (cov Y x (X x)) (cov Z x (X x))
  · apply (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
    exact CovariantDerivative.isTorsionFree_addOneForm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr hTorsion)
      (fun x u v => correction_symmetric _ _ _ u v)

end

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical LC connection with the supplied metric installed explicitly.
Keeping the metric as a parameter avoids unfolding a concrete ambient
metric constructor when elaborating the change of metric. -/
def metricLeviCivitaConnection
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) :
    CovariantDerivative I E (fun x : M => TangentSpace I x) :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  CovariantDerivative.leviCivitaConnection I M

theorem metricLeviCivitaConnection_apply_contactForm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    {A B : ℝ} (hA : A ≠ 0)
    (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (hTorsion : cov.torsion = 0)
    (h : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (eta : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Phi : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (hSym : ∀ x u v, h x u v = h x v u)
    (hSkew : ∀ x u v, h x (Phi x u) v = -h x u (Phi x v))
    (hEta : ∀ x u, eta x (Phi x u) = 0)
    (hMetric : ∀ x u v, g.inner x u v = pair A B (h x) (eta x) u v)
    (hDerivative : ∀ {Y Z : (x : M) → TangentSpace I x} {x : M},
      MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x →
      MDifferentiableAt I I.tangent (fun y => (⟨y, Z y⟩ : TangentBundle I M)) x →
      ∀ u : TangentSpace I x,
        mvfderiv I (fun y => g.inner y (Y y) (Z y)) x u =
          A * (h x (cov Y x u) (Z x) + h x (Y x) (cov Z x u)) +
            (B - A) * ((h x (Phi x u) (Y x) + eta x (cov Y x u)) * eta x (Z x) +
              eta x (Y x) * (h x (Phi x u) (Z x) + eta x (cov Z x u))))
    {Y : (x : M) → TangentSpace I x} {x : M}
    (hY : MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (u : TangentSpace I x) :
    metricLeviCivitaConnection g Y x u = cov Y x u +
      (B / A - 1) • (eta x (Y x) • Phi x u + eta x u • Phi x (Y x)) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hExplicit : (cov.addOneForm (fun x => correction (B / A - 1) (eta x) (Phi x))).IsLeviCivitaConnection := by
    apply isLeviCivitaConnection_add_contactForm hA cov hTorsion h eta Phi hSym hSkew hEta
    · intro x u v
      exact hMetric x u v
    · intro Y Z x hY hZ u
      exact hDerivative hY hZ u
  have hEq := CovariantDerivative.IsLeviCivitaConnection.uniqueness I
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I)) hExplicit hY u
  simpa only [metricLeviCivitaConnection, CovariantDerivative.addOneForm,
    add_apply, correction_apply] using hEq

end
end RicciVerification.Berger
