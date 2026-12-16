module

public import RicciVerification.MetricSectional
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-! Curvature numerators with all metric objects explicit.
The product-instance transport follows/adapts the proof of
ContMDiffRiemannianMetric.ricciTensor_prodTangentSpace in pinned Tau Ceti
c7c4564a2d2b8569c6b0b754ab2de02515355909, Copyright (c) 2026
The Tau Ceti contributors, Apache-2.0; LICENSES/Apache-2.0.txt.
The geometric product curvature identity itself is imported unchanged. -/
@[expose] public section
open Bundle Manifold CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  (gM : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (gN : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))

theorem metricCurvatureNumerator_mfderiv {f : M → N}
    (hf : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gM.toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
      TauCeti.IsLocalRiemannianIsometry I J f)
    (q : M) (u v : TangentSpace I q) :
    metricCurvatureNumerator gN (f q) (mfderiv I J f q u) (mfderiv I J f q v) =
      metricCurvatureNumerator gM q u v := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gM.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle gM
  letI := Bundle.instIsContMDiffRiemannianBundle gN
  exact hf.inner_curvatureTensor_mfderiv q u v v u

theorem metricCurvatureNumerator_prod (q : M × N)
    (u v : TangentSpace (I.prod J) q) :
    metricCurvatureNumerator (gM.prodTangentSpace gN) q u v =
      metricCurvatureNumerator gM q.1 (tangentSpaceProdEquiv q u).1 (tangentSpaceProdEquiv q v).1 +
      metricCurvatureNumerator gN q.2 (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2 := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gM.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
  letI := TauCeti.Manifold.instRiemannianBundleProd (I := I) (J := J) (M := M) (N := N)
  have hg : (⟨(gM.prodTangentSpace gN).toRiemannianMetric⟩ :
      RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
    rw [ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric]
    exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm
  letI := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd
    (I := I) (J := J) (M := M) (N := N) (n := ∞)
  let C := {g : RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _) //
    letI := g
    IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (TangentSpace (I.prod J) : M × N → Type _)}
  let A : C := ⟨⟨(gM.prodTangentSpace gN).toRiemannianMetric⟩, inferInstance⟩
  let B : C := ⟨TauCeti.Manifold.instRiemannianBundleProd, inferInstance⟩
  let χ : C → ℝ := fun g =>
    letI := g.val
    letI := g.property
    inner ℝ ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor q u v v) u
  have heq : A = B := Subtype.ext hg
  have h := congrArg χ heq
  change metricCurvatureNumerator (gM.prodTangentSpace gN) q u v = _ at h
  rw [h]
  dsimp only [χ, B]
  rw [← (leviCivitaConnection (I.prod J) (M × N)).riemannCurvatureTensor_apply q u v v u]
  rw [riemannCurvatureTensor_leviCivitaConnection_prod]
  simp only [riemannCurvatureTensor_apply, metricCurvatureNumerator]

end
end RicciVerification.Geometry
