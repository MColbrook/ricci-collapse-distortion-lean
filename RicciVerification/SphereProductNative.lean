module

public import RicciVerification.BlowdownSphereProduct

/-! Actual native tangent pairing and path-metric compatibility of the
finite-sphere L2 product. The sphere factor is the genuine round metric,
not its ambient chord distance. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance sphereNativeDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 @[instance_reducible] def sphereProductRiemannianBundle (p m : ℕ) (σ : ℝ) (hσ : 0<σ) :
    RiemannianBundle (TangentSpace (sphereProductModel p m) : SphereProductSpace p m → Type _) :=
    ⟨(sphereProductMetric p m σ hσ).toRiemannianMetric⟩

 theorem sphereProductMetric_inner {p m : ℕ} {σ : ℝ} (hσ : 0<σ) (q : SphereProductSpace p m)
    (v w : TangentSpace (sphereProductModel p m) q) :
    (sphereProductMetric p m σ hσ).inner q v w=
      inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1)+
      σ^2*Cartesian.roundBilinearForm q.2 v.2 w.2 := by
  rw [sphereProductMetric,ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply,scaledRoundMetric,MetricScaling.rescale_inner,
    Cartesian.roundMetric_inner,Geometry.euclideanSmoothMetric,ContMDiffRiemannianMetric.ofLE_inner]
  rfl

 theorem sphereProductMetric_flat_inner {p m : ℕ} {σ : ℝ} (hσ : 0<σ) (q : SphereProductSpace p m)
    (v w : TangentSpace (sphereProductModel p m) q) :
    (sphereProductMetric p m σ hσ).inner q v w=
      flatTensor m ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1))
        ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1))+
      σ^2*Cartesian.roundBilinearForm q.2 v.2 w.2 := by
  rw [sphereProductMetric_inner hσ]
  congr 1
  change inner ℝ _ _=inner ℝ
    (flatCoordinates m ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 v.1)))
    (flatCoordinates m ((flatCoordinates m).symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1 w.1)))
  rw [(flatCoordinates m).apply_symm_apply,(flatCoordinates m).apply_symm_apply]

 theorem sphereProductPathMetric_isRiemannian {p : ℕ} (hp : p≠0) (m : ℕ) (σ : ℝ) (hσ : 0<σ) :
    letI := sphereProductRiemannianBundle p m σ hσ
    letI : PseudoEMetricSpace (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
    IsRiemannianManifold (sphereProductModel p m) (SphereProductSpace p m) := by
  letI : ConnectedSpace (Cartesian.RoundSphere p) := roundSphere_connected hp
  exact Geometry.pathMetric_isRiemannian (sphereProductMetric p m σ hσ)

#print axioms sphereProductMetric_inner
#print axioms sphereProductMetric_flat_inner
#print axioms sphereProductPathMetric_isRiemannian
end
end RicciVerification.Blowdown