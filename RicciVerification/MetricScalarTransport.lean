module

public import RicciVerification.MetricScalarOperators
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

/-! Naturality of the actual scalar operators with both supplied metrics
explicit. The generic metric objects remain opaque in the proofs, avoiding
accidental use of ambient default metric instances. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace RicciVerification.Berger
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (gN : ContMDiffRiemannianMetric J ∞ F (fun y : N => TangentSpace J y))
  {f : M → N}
  (hf : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
    letI : RiemannianBundle (fun y : N => TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I J f)

include hf

theorem metricHessian_comp {u : N → ℝ} {x : M}
    (hu : ContMDiffAt J 𝓘(ℝ, ℝ) 2 u (f x)) (v w : TangentSpace I x) :
    metricHessian gM (u ∘ f) x v w =
      metricHessian gN u (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  letI : RiemannianBundle (fun y : N => TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨gM.inner, gM.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle J 1 F (fun y : N => TangentSpace J y) :=
    ⟨gN.inner, gN.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hf' : TauCeti.IsLocalRiemannianIsometry I J f := hf
  exact hf'.hessian_comp hu v w

theorem metricLaplacian_comp {u : N → ℝ} {x : M}
    (hu : ContMDiffAt J 𝓘(ℝ, ℝ) 2 u (f x)) :
    metricLaplacian gM (u ∘ f) x = metricLaplacian gN u (f x) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  letI : RiemannianBundle (fun y : N => TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨gM.inner, gM.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle J 1 F (fun y : N => TangentSpace J y) :=
    ⟨gN.inner, gN.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  have hf' : TauCeti.IsLocalRiemannianIsometry I J f := hf
  exact hf'.laplaceBeltrami_comp hu

theorem metricGradientNormSq_comp {u : N → ℝ} {x : M}
    (hu : MDifferentiableAt J 𝓘(ℝ, ℝ) u (f x)) :
    metricGradientNormSq gM (u ∘ f) x = metricGradientNormSq gN u (f x) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  letI : RiemannianBundle (fun y : N => TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  have hf' : TauCeti.IsLocalRiemannianIsometry I J f := hf
  exact congrArg (fun t : ℝ => t ^ 2) (hf'.norm_mgradient_comp hu)

end
end RicciVerification.Berger
