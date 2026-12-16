module

public import RicciVerification.VariableBergerDifference
public import RicciVerification.VariableBergerConnectionBridge

/-! Actual Levi-Civita connection of the genuine smooth varying Berger metric.
No connection or curvature formula is among the geometric assumptions. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

def connection (m : ℕ) (A B : ℝ → ℝ) :
    CovariantDerivative (model m) (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : Space m => TangentSpace (model m) q) :=
  (referenceConnection m).addOneForm (connectionDifference A B)

def leviCivitaConnection (m : ℕ) (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r) :
    CovariantDerivative (model m) (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : Space m => TangentSpace (model m) q) :=
  Berger.metricLeviCivitaConnection (riemannianMetric m A B hA hB hAp hBp)

theorem leviCivitaConnection_apply {m : ℕ} (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    {Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (u : TangentSpace (model m) q) :
    leviCivitaConnection m A B hA hB hAp hBp Y q u =
      referenceConnection m Y q u + connectionDifference A B q (Y q) u := by
  apply metricLeviCivitaConnection_apply_difference
    (riemannianMetric m A B hA hB hAp hBp) (referenceConnection m)
    (referenceConnection_torsion m) (connectionDifference A B) (connectionDifference_symm A B)
  · intro Y Z q hY hZ u
    rw [riemannianMetric_inner_deriv A B hA hB hAp hBp hY hZ u]
    have hK := connectionDifference_compatibility A B hA hB hAp hBp q u (Y q) (Z q)
    linear_combination -hK
  · exact hY

#print axioms leviCivitaConnection_apply

end
end RicciVerification.VariableBerger
