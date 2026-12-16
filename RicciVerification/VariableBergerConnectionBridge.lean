module

public import RicciVerification.BergerConnectionBridge
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! A genuine Levi-Civita uniqueness adapter for an explicitly supplied
metric derivative and symmetric connection-difference tensor. -/
@[expose] public section
open Bundle CovariantDerivative
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.VariableBerger
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricLeviCivitaConnection_apply_difference
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (hTorsion : cov.torsion = 0)
    (K : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hSym : ∀ x u v, K x u v = K x v u)
    (hDerivative : ∀ {Y Z : (x : M) → TangentSpace I x} {x : M},
      MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x →
      MDifferentiableAt I I.tangent (fun y => (⟨y, Z y⟩ : TangentBundle I M)) x →
      ∀ u : TangentSpace I x,
        mvfderiv I (fun y => g.inner y (Y y) (Z y)) x u =
          g.inner x (cov Y x u) (Z x) + g.inner x (Y x) (cov Z x u) +
          g.inner x (K x (Y x) u) (Z x) + g.inner x (Y x) (K x (Z x) u))
    {Y : (x : M) → TangentSpace I x} {x : M}
    (hY : MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (u : TangentSpace I x) :
    Berger.metricLeviCivitaConnection g Y x u = cov Y x u + K x (Y x) u := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hExplicit : (cov.addOneForm K).IsLeviCivitaConnection := by
    refine ⟨?_, ?_⟩
    · rw [CovariantDerivative.isMetricCompatible_iff]
      intro x X Y Z hX hY hZ
      change mvfderiv I (fun y => g.inner y (Y y) (Z y)) x (X x) = _
      rw [hDerivative hY hZ (X x)]
      change _ = g.inner x (cov Y x (X x) + K x (Y x) (X x)) (Z x) +
        g.inner x (Y x) (cov Z x (X x) + K x (Z x) (X x))
      simp only [map_add, add_apply]
      ring
    · apply (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
      exact CovariantDerivative.isTorsionFree_addOneForm
        ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr hTorsion) hSym
  have hEq := CovariantDerivative.IsLeviCivitaConnection.uniqueness I
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I)) hExplicit hY u
  simpa only [Berger.metricLeviCivitaConnection, CovariantDerivative.addOneForm,
    add_apply] using hEq

#print axioms metricLeviCivitaConnection_apply_difference

end
end RicciVerification.VariableBerger
