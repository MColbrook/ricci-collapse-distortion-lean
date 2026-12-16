module

public import RicciVerification.InfiniteMovingNative

/-! True local invertibility of the full-source infinite-sphere maps
from actual positive lower jet bounds. The kernel-checked energy identity
forces the real mfderiv to be injective. Equal finite dimensions and the
canonical inverse-function theorem then give actual local diffeomorphisms.
No inverse chart or coverage conclusion is presumed as a supplier. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 theorem infiniteMoving_model_finrank (p m : ℕ) :
    Module.finrank ℝ (InfiniteFlatSpace p m)=Module.finrank ℝ (Cartesian.Space p m) := by
  simp [InfiniteFlatSpace,Cartesian.Space]
  omega

 theorem infiniteMovingMap_injective_mfderiv_of_factor {p m : ℕ} {r R C : ℝ}
    (hr : 0<r) (hR : 0<R) (q : InfiniteFlatSpace p m)
    (hq : 0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hLower : ∀u : InfiniteFlatSpace p m,
      inner ℝ u u≤C ^ 2* infiniteMovingTensor p m r R q u u) :
    Function.Injective
      (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q) := by
  intro v w he
  by_contra hne
  let u : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q := v-w
  have hu : u≠0 := sub_ne_zero.mpr hne
  have hdu : mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m)
      (infiniteMovingMap p m r R) q u=0 := by
    change mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m)
      (infiniteMovingMap p m r R) q (v-w)=0
    rw [map_sub,he,sub_self]
  have hE := infiniteMovingMap_rescaled_inner hr hR q hq u u
  simp only [hdu,map_zero] at hE
  have hu' : NormedSpace.fromTangentSpace (𝕜 := ℝ) q u≠0 := by
    intro hz
    exact hu ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).injective (by simpa only [map_zero] using hz))
  have hp := real_inner_self_pos.mpr hu'
  have hb := hLower (NormedSpace.fromTangentSpace (𝕜 := ℝ) q u)
  rw [←hE,mul_zero] at hb
  exact not_le_of_gt hp hb

 theorem infiniteMovingMap_isLocalDiffeomorphAt_of_factor {p m : ℕ} {r R C : ℝ}
    (hr : 0<r) (hR : 0<R) (q : InfiniteFlatSpace p m)
    (hq : 0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hLower : ∀u : InfiniteFlatSpace p m,
      inner ℝ u u≤C ^ 2* infiniteMovingTensor p m r R q u u) :
    IsLocalDiffeomorphAt 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) ∞
      (infiniteMovingMap p m r R) q := by
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (infiniteMovingMap_smooth p m r R).contMDiffOn isOpen_univ (Set.mem_univ q)
    BoundarylessManifold.isInteriorPoint (by simp)
    (infiniteMovingMap_injective_mfderiv_of_factor (C := C) hr hR q hq hLower)
    (infiniteMoving_model_finrank p m)

#print axioms infiniteMoving_model_finrank
#print axioms infiniteMovingMap_injective_mfderiv_of_factor
#print axioms infiniteMovingMap_isLocalDiffeomorphAt_of_factor
end
end RicciVerification.Blowdown
