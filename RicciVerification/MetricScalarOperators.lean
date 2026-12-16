module

public import RicciVerification.BergerConnectionBridge
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-! Genuine scalar differential operators with the supplied smooth metric
installed explicitly. These wrappers avoid hidden default tangent metrics. -/

@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace RicciVerification.Berger
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))

def metricGradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  mgradient I f x

def metricGradientNormSq (f : M → ℝ) (x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ‖mgradient I f x‖ ^ 2

def metricHessian (f : M → ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  hessian I f x u v

def metricLaplacian (f : M → ℝ) (x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  laplaceBeltrami I f x

theorem metricGradient_inner (f : M → ℝ) (x : M) (u : TangentSpace I x) :
    g.inner x (metricGradient g f x) u = mvfderiv I f x u := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  change inner ℝ (mgradient I f x) u = _
  exact inner_mgradient (I := I) (f := f) (x := x) u

theorem metricGradient_eq (f : M → ℝ) (x : M) (v : TangentSpace I x)
    (hv : ∀ u, g.inner x v u = mvfderiv I f x u) : metricGradient g f x = v := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro u
  change g.inner x (metricGradient g f x) u = g.inner x v u
  rw [metricGradient_inner, hv]

theorem metricGradientNormSq_eq (f : M → ℝ) (x : M) :
    metricGradientNormSq g f x = g.inner x (metricGradient g f x) (metricGradient g f x) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  change ‖mgradient I f x‖ ^ 2 = inner ℝ (mgradient I f x) (mgradient I f x)
  exact (real_inner_self_eq_norm_sq _).symm

theorem metricHessian_eq_pair (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    metricHessian g f x u v =
      g.inner x (metricLeviCivitaConnection g (metricGradient g f) x u) v := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  rw [metricHessian, ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient]
  rfl

theorem metricLaplacian_eq_trace (f : M → ℝ) (x : M) :
    metricLaplacian g f x = LinearMap.trace ℝ (TangentSpace I x)
      (metricLeviCivitaConnection g (metricGradient g f) x).toLinearMap := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  rw [metricLaplacian, laplaceBeltrami_def, divergence_def]
  rfl

end
end RicciVerification.Berger
