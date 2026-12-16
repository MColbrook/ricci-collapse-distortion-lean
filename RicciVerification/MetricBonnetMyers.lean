module

public import TauCeti.Geometry.Manifold.Riemannian.Comparison.BonnetMyers
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-! Explicit-metric adapter for the genuine complete-manifold
Bonnet--Myers theorem, reused from pinned TauCeti (Axel Delaval,
Zhiyuan Zhang and Leheng Chen, Apache-2.0). -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped Bundle ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Geometry
noncomputable section

 theorem metric_diameter_upper_of_ricci
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : M => TangentSpace I q))
    (hdist : letI : RiemannianBundle (fun q : M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      IsRiemannianManifold I M)
    {lowerBound : ℝ} (hbound : 0 < lowerBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ q : M, ∀ u : TangentSpace I q,
      lowerBound * g.inner q u u ≤ g.ricciTensor q u u) :
    Metric.diam (Set.univ : Set M) ≤
      Real.pi * Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / lowerBound) := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun q : M => TangentSpace I q) :=
    Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M => TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  letI : IsRiemannianManifold I M := hdist
  have hRic' : ∀ q : M, ∀ u : TangentSpace I q,
      lowerBound * ‖u‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor q u u := by
    intro q u
    simpa only [g.norm_sq, g.ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl)] using hRic q u
  exact TauCeti.Manifold.diam_le_pi_mul_sqrt_of_pos_mul_norm_sq_le_ricciTensor hbound hdim hRic'

#print axioms metric_diameter_upper_of_ricci

end
end RicciVerification.Geometry