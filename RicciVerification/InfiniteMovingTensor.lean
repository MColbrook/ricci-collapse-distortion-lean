module

public import RicciVerification.InfiniteMovingCoordinates
public import RicciVerification.MovingPolarNative

/-! Native differential components of the literal Euclidean-to-source
moving maps in the infinite-sphere regime, and a concrete
coordinate bilinear field for the subsequent source-energy bridge. The original source
and its Heisenberg contact form remain in movingTensor. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section
local instance infiniteTensorSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def infiniteBaseCoordinates (p m : ℕ) : InfiniteFlatSpace p m →L[ℝ] FlatSpace m :=
    (ContinuousLinearMap.fst ℝ (FlatSpace m) (EuclideanSpace ℝ (Fin p))).comp
      (infiniteCoordinates p m).symm.toContinuousLinearMap
 def infiniteAngularCoordinates (p m : ℕ) : InfiniteFlatSpace p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (ContinuousLinearMap.snd ℝ (FlatSpace m) (EuclideanSpace ℝ (Fin p))).comp
      (infiniteCoordinates p m).symm.toContinuousLinearMap
 def infiniteReducedCoordinates (p m : ℕ) : InfiniteFlatSpace p m →L[ℝ] Reduced.Space m :=
    (flatCoordinates m).symm.toContinuousLinearMap.comp (infiniteBaseCoordinates p m)

 theorem infiniteReducedCoordinates_flat (p m : ℕ) (q : InfiniteFlatSpace p m) :
    flatCoordinates m (infiniteReducedCoordinates p m q)=infiniteBaseCoordinates p m q :=
    (flatCoordinates m).apply_symm_apply _

 theorem infiniteSphereInput_mfderiv_fst (p m : ℕ) (η : ℝ) (q : InfiniteFlatSpace p m)
    (v : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (infiniteSphereInput p m η q).1
      (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) (sphereProductModel p m) (infiniteSphereInput p m η) q v).1=
        infiniteBaseCoordinates p m (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) := by
  have hU := (infiniteSphereInput_smooth p m η).mdifferentiableAt (x := q) (by simp)
  have hP := hU.mfderiv_fst_apply v
  have hD := (infiniteBaseCoordinates p m).hasFDerivAt.mfderiv_apply v
  change mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,FlatSpace m) (infiniteBaseCoordinates p m) q v=
    (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) (sphereProductModel p m) (infiniteSphereInput p m η) q v).1 at hP
  rw [←hP,hD]
  rfl

 theorem infiniteSphereInput_mfderiv_snd (p m : ℕ) (η : ℝ) (q : InfiniteFlatSpace p m)
    (v : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q) :
    (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) (sphereProductModel p m) (infiniteSphereInput p m η) q v).2=
      mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (scaledSphereStereoChart p η)
        (infiniteAngularCoordinates p m q)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (infiniteAngularCoordinates p m q)).symm
          (infiniteAngularCoordinates p m (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v))) := by
  have hU := (infiniteSphereInput_smooth p m η).mdifferentiableAt (x := q) (by simp)
  have hP := hU.mfderiv_snd_apply v
  rw [←hP]
  change mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) (𝓡 p)
    (scaledSphereStereoChart p η ∘ infiniteAngularCoordinates p m) q v=_
  have haSmooth : ContMDiff 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) ∞
      (infiniteAngularCoordinates p m) := (infiniteAngularCoordinates p m).contDiff.contMDiff
  have ha := haSmooth.mdifferentiableAt (x := q) (by simp)
  have hs := (scaledSphereStereoChart_contMDiff p η).mdifferentiableAt
    (x := infiniteAngularCoordinates p m q) (by simp)
  rw [mfderiv_comp_apply q hs ha v,(infiniteAngularCoordinates p m).hasFDerivAt.mfderiv_apply]

 def infiniteMovingTensor (p m : ℕ) (r R : ℝ) (q : InfiniteFlatSpace p m) :
    InfiniteFlatSpace p m →L[ℝ] InfiniteFlatSpace p m →L[ℝ] ℝ :=
    (movingTensor m r R (infiniteReducedCoordinates p m q)).bilinearComp
      (infiniteReducedCoordinates p m) (infiniteReducedCoordinates p m)+
    (paperF (Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))/paperF r)^2 •
      (sphereStereoTensor p ((R/paperF r) • infiniteAngularCoordinates p m q)).bilinearComp
        (infiniteAngularCoordinates p m) (infiniteAngularCoordinates p m)

 theorem infiniteMovingTensor_apply (p m : ℕ) (r R : ℝ) (q v w : InfiniteFlatSpace p m) :
    infiniteMovingTensor p m r R q v w=
      movingTensor m r R (infiniteReducedCoordinates p m q)
        (infiniteReducedCoordinates p m v) (infiniteReducedCoordinates p m w)+
      (paperF (Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))/paperF r)^2*
        sphereStereoTensor p ((R/paperF r) • infiniteAngularCoordinates p m q)
          (infiniteAngularCoordinates p m v) (infiniteAngularCoordinates p m w) := rfl

#print axioms infiniteReducedCoordinates_flat
#print axioms infiniteSphereInput_mfderiv_fst
#print axioms infiniteSphereInput_mfderiv_snd
#print axioms infiniteMovingTensor_apply
end
end RicciVerification.Blowdown
