module

public import RicciVerification.MetricRicciRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-! Actual metric-bound sectional curvature and its continuous numerator.
The numerator is continuous even at dependent or zero tangent pairs. -/
@[expose] public section
open Bundle Manifold CovariantDerivative
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

def metricCurvatureNumerator (q : M) (u v : TangentSpace I q) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  inner ℝ ((leviCivitaConnection I M).curvatureTensor q u v v) u

def metricSectionalCurvature (q : M) (u v : TangentSpace I q) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q u v

theorem metricCurvatureNumerator_continuous
    {U V : (q : M) → TangentSpace I q}
    (hU : ContMDiff I I.tangent ∞ (fun q => (⟨q,U q⟩ : TangentBundle I M)))
    (hV : ContMDiff I I.tangent ∞ (fun q => (⟨q,V q⟩ : TangentBundle I M))) :
    Continuous (fun q => metricCurvatureNumerator g q (U q) (V q)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hR := (leviCivitaConnection I M).contMDiff_curvatureTensor
    (f := id) (n := ∞) le_rfl hU hV hV
  have h := g.contMDiff_inner hR hU
  simpa only [metricCurvatureNumerator, g.inner_eq, id_eq] using h.continuous

theorem metricSectional_nonneg_of_numerator {q : M} {u v : TangentSpace I q}
    (h : 0 ≤ metricCurvatureNumerator g q u v) :
    0 ≤ metricSectionalCurvature g q u v := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change 0 ≤ (leviCivitaConnection I M).sectionalCurvature _ q u v
  rw [CovariantDerivative.sectionalCurvature_apply]
  exact div_nonneg h (Matrix.posSemidef_gram ℝ ![u,v]).det_nonneg

theorem metricNumerator_nonneg_of_sectional {q : M}
    (h : ∀ u v : TangentSpace I q, 0 ≤ metricSectionalCurvature g q u v)
    (u v : TangentSpace I q) : 0 ≤ metricCurvatureNumerator g q u v := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnum := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
    (isMetricCompatible_leviCivitaConnection I) q v 0).1 (fun u _ => h u v) u
  simpa only [zero_mul, metricCurvatureNumerator] using hnum

end
end RicciVerification.Geometry
