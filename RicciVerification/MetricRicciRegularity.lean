module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-! Genuine Ricci pairing regularity for an explicitly supplied smooth
metric, kept generic to preserve native bundle topology dictionaries. -/
@[expose] public section
open Bundle Manifold
open scoped Bundle ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Geometry
noncomputable section

 theorem metric_ricci_pairing_continuous
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : M => TangentSpace I q))
    {Y Z : (q : M) → TangentSpace I q}
    (hY : ContMDiff I I.tangent ∞ (fun q : M => (⟨q, Y q⟩ : TangentBundle I M)))
    (hZ : ContMDiff I I.tangent ∞ (fun q : M => (⟨q, Z q⟩ : TangentBundle I M))) :
    Continuous (fun q : M => g.ricciTensor q (Y q) (Z q)) := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun q : M => TangentSpace I q) :=
    Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro q
  have h := (CovariantDerivative.leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
    (hY.contMDiffAt (x := q)) (hZ.contMDiffAt (x := q))
  simpa only [g.ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl)] using h.continuousAt

#print axioms metric_ricci_pairing_continuous

end
end RicciVerification.Geometry