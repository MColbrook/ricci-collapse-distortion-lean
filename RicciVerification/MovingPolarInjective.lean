module

public import RicciVerification.MovingPolarCoordinates
public import RicciVerification.SignedPolarInjective

/-! Genuine moving polar injectivity and local invertibility on positive
physical radii. The moving coordinates are a proved global diffeomorphism;
the signed polar map has the already proved positive-region properties.
No embedding or metric-distance conclusion is a hypothesis. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance movingInjectiveSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 theorem movingPolarMap_injOn_positive {p m : ℕ} {r R : ℝ} (hR : R≠0) :
    Set.InjOn (movingPolarMap p m r R)
      {q | 0<Reduced.radial (movingSphereBase m r R q.1)} := by
  intro q hq q' hq' he
  have hs : movingSphereCoordinates p m r R q=movingSphereCoordinates p m r R q' :=
    signedPolarMap_injOn_positive p m hq hq' he
  have hbase : movingSphereBase m r R q.1=movingSphereBase m r R q'.1 := congrArg Prod.fst hs
  have hang : q.2=q'.2 := congrArg (fun z : SignedPolarSpace p m => z.2) hs
  unfold movingSphereBase at hbase
  have hf := (movingChart_left (m := m) hR r).injective hbase
  exact Prod.ext ((flatCoordinates m).symm.injective hf) hang

 theorem movingSphereCoordinates_isLocalDiffeomorphAt {p m : ℕ} {r R : ℝ} (hR : R≠0)
    (q : SphereProductSpace p m) :
    IsLocalDiffeomorphAt (sphereProductModel p m) (signedPolarModel p m) ∞
      (movingSphereCoordinates p m r R) q := by
  have he : ⇑(movingSphereCoordinatesDiffeomorph p m r R hR)=movingSphereCoordinates p m r R :=
    funext fun a => movingSphereCoordinatesDiffeomorph_apply hR a
  rw [←he]
  exact (movingSphereCoordinatesDiffeomorph p m r R hR).isLocalDiffeomorph q

 theorem movingPolarMap_isLocalDiffeomorphAt {p m : ℕ} {r R : ℝ} (hR : R≠0)
    (q : SphereProductSpace p m) (hr : 0<Reduced.radial (movingSphereBase m r R q.1)) :
    IsLocalDiffeomorphAt (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) ∞
      (movingPolarMap p m r R) q :=
    (movingSphereCoordinates_isLocalDiffeomorphAt hR q).comp
      (hg := signedPolarMap_isLocalDiffeomorphAt (movingSphereCoordinates p m r R q) hr)

#print axioms movingPolarMap_injOn_positive
#print axioms movingSphereCoordinates_isLocalDiffeomorphAt
#print axioms movingPolarMap_isLocalDiffeomorphAt
end
end RicciVerification.Blowdown