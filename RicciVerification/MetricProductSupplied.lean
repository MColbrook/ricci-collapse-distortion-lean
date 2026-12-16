module

public import RicciVerification.MetricProductIncomplete

/-! Supplied-metric adapter for the exact Euclidean L2 product identity.
The smooth metric on the incomplete second factor is explicit. Equality
with the canonical product distance follows from its actual tangent norm,
not from a maximum-product metric or a completeness assumption. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff ENNReal Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Geometry
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold J ∞ N]

 def euclideanSmoothMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
    (riemannianMetricVectorSpace E).ofLE (m := ∞) le_top

 theorem intrinsicEDist_euclidean_prod_eq_l2
    (gN : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    (hdistN : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
      IsRiemannianManifold J N) (x x' : E) (y y' : N) :
    MetricScaling.intrinsicEDist ((euclideanSmoothMetric E).prodTangentSpace gN) (x,y) (x',y') =
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y')^2)) := by
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _) :=
    ⟨gN.inner,gN.contMDiff,fun _ _ _ => rfl⟩
  letI : IsRiemannianManifold J N := hdistN
  have h := riemannianEDist_euclidean_prod_eq_l2 (J := J) x x' y y'
  have hdiag (q : E × N) (v : TangentSpace ((𝓘(ℝ,E)).prod J) q) :
      ((euclideanSmoothMetric E).prodTangentSpace gN).inner q v v = ‖v‖^2 := by
    rw [ContMDiffRiemannianMetric.prodTangentSpace_inner,
      ←real_inner_self_eq_norm_sq,inner_tangentSpace_prod]
    simp only [euclideanSmoothMetric,ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  have hd := TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul
    (g := (euclideanSmoothMetric E).prodTangentSpace gN) (C := 1) one_ne_zero
    (fun q v => by simpa only [NNReal.coe_one,one_pow,one_mul] using hdiag q v)
    (x,y) (x',y')
  rw [ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq] at hd
  simp only [ENNReal.coe_one,one_mul] at hd
  exact hd.trans h

#print axioms intrinsicEDist_euclidean_prod_eq_l2
end
end RicciVerification.Geometry
