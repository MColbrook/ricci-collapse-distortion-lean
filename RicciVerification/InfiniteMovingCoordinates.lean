module

public import RicciVerification.ScaledSphereStereographic
public import RicciVerification.InfiniteBlowdownCoordinates
public import RicciVerification.MovingFiniteSphereLimit

/-! Actual full-source moving maps for the unbounded spherical-radius
regime. The literal Euclidean coordinates and genuine scaled smooth
sphere chart are composed with the actual moving polar map. Smoothness,
marked points and positive-radius injectivity are proved from those
existing maps; no metric-limit conclusion is assumed. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section
local instance infiniteMovingSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def infiniteSphereInput (p m : ℕ) (η : ℝ) (q : InfiniteFlatSpace p m) : SphereProductSpace p m :=
    (((infiniteCoordinates p m).symm q).1,
      scaledSphereStereoChart p η ((infiniteCoordinates p m).symm q).2)

 theorem infiniteSphereInput_smooth (p m : ℕ) (η : ℝ) :
    ContMDiff 𝓘(ℝ,InfiniteFlatSpace p m) (sphereProductModel p m) ∞ (infiniteSphereInput p m η) :=
    by
  let B : InfiniteFlatSpace p m →L[ℝ] FlatSpace m :=
    (ContinuousLinearMap.fst ℝ (FlatSpace m) (EuclideanSpace ℝ (Fin p))).comp
      (infiniteCoordinates p m).symm.toContinuousLinearMap
  let A : InfiniteFlatSpace p m →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (ContinuousLinearMap.snd ℝ (FlatSpace m) (EuclideanSpace ℝ (Fin p))).comp
      (infiniteCoordinates p m).symm.toContinuousLinearMap
  have hB : ContMDiff 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,FlatSpace m) ∞ B := B.contDiff.contMDiff
  have hA : ContMDiff 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) ∞ A := A.contDiff.contMDiff
  exact hB.prodMk ((scaledSphereStereoChart_contMDiff p η).comp hA)

 theorem infiniteSphereInput_zero (p m : ℕ) (η : ℝ) :
    infiniteSphereInput p m η 0=sphereProductBasepoint p m := by
  simp [infiniteSphereInput,sphereProductBasepoint,scaledSphereStereoChart_zero]

 theorem infiniteSphereInput_injective (p m : ℕ) {η : ℝ} (hη : η≠0) :
    Function.Injective (infiniteSphereInput p m η) := by
  intro x y he
  have h1 : ((infiniteCoordinates p m).symm x).1=((infiniteCoordinates p m).symm y).1 := congrArg (fun z : SphereProductSpace p m => z.1) he
  have h2 := scaledSphereStereoChart_injective p hη (congrArg (fun z : SphereProductSpace p m => z.2) he)
  exact (infiniteCoordinates p m).symm.injective (Prod.ext h1 h2)

 def infiniteMovingMap (p m : ℕ) (r R : ℝ) : InfiniteFlatSpace p m → Cartesian.Space p m :=
    movingPolarMap p m r R ∘ infiniteSphereInput p m (R/paperF r)

 theorem infiniteMovingMap_smooth (p m : ℕ) (r R : ℝ) :
    ContMDiff 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) ∞ (infiniteMovingMap p m r R) :=
    (movingPolarMap_smooth p m r R).comp (infiniteSphereInput_smooth p m (R/paperF r))

 theorem infiniteMovingMap_basepoint (p m : ℕ) (r R : ℝ) :
    infiniteMovingMap p m r R 0=movingFullBasepoint p m r := by
  rw [infiniteMovingMap,Function.comp_apply,infiniteSphereInput_zero,movingPolarMap_basepoint]

 theorem infiniteMovingMap_injOn_positive {p m : ℕ} {r R : ℝ} (hr : 0<r) (hR : R≠0) :
    Set.InjOn (infiniteMovingMap p m r R)
      {q : InfiniteFlatSpace p m | 0<Reduced.radial (movingSphereBase m r R ((infiniteCoordinates p m).symm q).1)} := by
  intro x hx y hy he
  have hη : R/paperF r≠0 := div_ne_zero hR (paperF_pos hr).ne'
  have hs : infiniteSphereInput p m (R/paperF r) x=infiniteSphereInput p m (R/paperF r) y :=
    @movingPolarMap_injOn_positive p m r R hR
      (infiniteSphereInput p m (R/paperF r) x) hx
      (infiniteSphereInput p m (R/paperF r) y) hy he
  exact infiniteSphereInput_injective p m hη hs

#print axioms infiniteSphereInput_smooth
#print axioms infiniteSphereInput_zero
#print axioms infiniteSphereInput_injective
#print axioms infiniteMovingMap_smooth
#print axioms infiniteMovingMap_basepoint
#print axioms infiniteMovingMap_injOn_positive
end
end RicciVerification.Blowdown
