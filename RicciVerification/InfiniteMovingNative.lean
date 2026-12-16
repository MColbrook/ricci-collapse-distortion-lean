module

public import RicciVerification.InfiniteMovingTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Native full-source energy identity for the infinite-sphere moving
maps. The scaled sphere derivative contributes its exact eta^2 factor;
source distance scaling and eta=R/paperF(r) cancel algebraically. The
remaining field retains the actual moving radial-Heisenberg tensor.
No ambient distance comparison or convergence is presumed. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section
local instance infiniteNativeSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

private lemma infinite_spherical_scale_cancel {R a b : ℝ} (hR : R≠0) (ha : a≠0) :
    (b/R)^2*(R/a)^2=(b/a)^2 := by
  field_simp [hR,ha]

 theorem infiniteMovingMap_rescaled_inner {p m : ℕ} {r R : ℝ} (hr : 0<r) (hR : 0<R)
    (q : InfiniteFlatSpace p m)
    (hq : 0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (v w : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q) :
    (fullRescaledRiemannianMetric p m hR).inner (infiniteMovingMap p m r R q)
      (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q v)
      (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q w)=
        infiniteMovingTensor p m r R q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q w) := by
  have hf := (movingPolarMap_smooth p m r R).mdifferentiableAt
    (x := infiniteSphereInput p m (R/paperF r) q) (by simp)
  have hg := (infiniteSphereInput_smooth p m (R/paperF r)).mdifferentiableAt (x := q) (by simp)
  have hd (z : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q) :
      mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q z=
        mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m r R)
          (infiniteSphereInput p m (R/paperF r) q)
          (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) (sphereProductModel p m)
            (infiniteSphereInput p m (R/paperF r)) q z) :=
    mfderiv_comp_apply q hf hg z
  dsimp only [infiniteMovingMap,Function.comp_apply] at hd ⊢
  rw [hd,hd,movingPolarMap_rescaled_inner hR (infiniteSphereInput p m (R/paperF r) q) hq]
  unfold movingPolarEnergy
  erw [infiniteSphereInput_mfderiv_fst,infiniteSphereInput_mfderiv_fst,
    infiniteSphereInput_mfderiv_snd,infiniteSphereInput_mfderiv_snd,
    scaledSphereStereoChart_round_pairing]
  let V : InfiniteFlatSpace p m := NormedSpace.fromTangentSpace (𝕜 := ℝ) q v
  let W : InfiniteFlatSpace p m := NormedSpace.fromTangentSpace (𝕜 := ℝ) q w
  change movingTensor m r R (infiniteReducedCoordinates p m q)
      (infiniteReducedCoordinates p m V) (infiniteReducedCoordinates p m W)+
    (paperF (Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))/R)^2*
      ((R/paperF r)^2*sphereStereoTensor p ((R/paperF r) • infiniteAngularCoordinates p m q)
        (infiniteAngularCoordinates p m V) (infiniteAngularCoordinates p m W))=
      infiniteMovingTensor p m r R q V W
  rw [infiniteMovingTensor_apply]
  rw [←mul_assoc,infinite_spherical_scale_cancel hR.ne' (paperF_pos hr).ne']

#print axioms infiniteMovingMap_rescaled_inner
end
end RicciVerification.Blowdown
