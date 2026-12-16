module

public import RicciVerification.BlowdownFullMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Genuine stereographic sphere coordinates for the unbounded spherical
radius regime. The smooth inverse, orthogonal-basis isometry and actual
Frechet derivative at zero reuse Heather Macbeth's Mathlib sphere proofs
and the Mathlib orthonormal-basis contributors (Apache-2.0). The exact
actual derivative at zero is isometric; no metric limit is assumed. -/
@[expose] public section
open Bundle Manifold Metric Module
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance stereoSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def sphereStereoBasis (p : ℕ) :
    (ℝ ∙ (-(axisDirection p : Cartesian.AngularAmbient p)))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton p (ne_zero_of_mem_unit_sphere (-axisDirection p))).repr

 def sphereStereoAmbient (p : ℕ) : EuclideanSpace ℝ (Fin p) → Cartesian.AngularAmbient p :=
    stereoInvFunAux (-(axisDirection p : Cartesian.AngularAmbient p)) ∘
      Subtype.val ∘ (sphereStereoBasis p).symm

 theorem sphereStereoAmbient_mem (p : ℕ) (w : EuclideanSpace ℝ (Fin p)) :
    sphereStereoAmbient p w ∈ Metric.sphere (0 : Cartesian.AngularAmbient p) 1 :=
    stereoInvFunAux_mem (norm_eq_of_mem_sphere (-axisDirection p)) ((sphereStereoBasis p).symm w).property

 def sphereStereoChart (p : ℕ) (w : EuclideanSpace ℝ (Fin p)) : Cartesian.RoundSphere p :=
    ⟨sphereStereoAmbient p w,sphereStereoAmbient_mem p w⟩

 theorem sphereStereoAmbient_contDiff (p : ℕ) : ContDiff ℝ ∞ (sphereStereoAmbient p) :=
    (contDiff_stereoInvFunAux.comp
      ((ℝ ∙ (-(axisDirection p : Cartesian.AngularAmbient p)))ᗮ.subtypeL.contDiff.comp
        (sphereStereoBasis p).symm.toContinuousLinearEquiv.contDiff))

 theorem sphereStereoChart_contMDiff (p : ℕ) :
    ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) ∞ (sphereStereoChart p) := by
  exact (sphereStereoAmbient_contDiff p).contMDiff.codRestrict_sphere (sphereStereoAmbient_mem p)

 theorem sphereStereoChart_zero (p : ℕ) : sphereStereoChart p 0=axisDirection p := by
  apply Subtype.ext
  simp [sphereStereoChart,sphereStereoAmbient,stereoInvFunAux,smul_smul]

 theorem sphereStereoChart_injective (p : ℕ) : Function.Injective (sphereStereoChart p) := by
  have hinv (w : EuclideanSpace ℝ (Fin p)) :
      stereoToFun (-(axisDirection p : Cartesian.AngularAmbient p)) (sphereStereoAmbient p w)=
        (sphereStereoBasis p).symm w :=
    stereo_right_inv (norm_eq_of_mem_sphere (-axisDirection p)) ((sphereStereoBasis p).symm w)
  intro x y he
  have h := congrArg (fun q : Cartesian.RoundSphere p =>
    stereoToFun (-(axisDirection p : Cartesian.AngularAmbient p)) (q : Cartesian.AngularAmbient p)) he
  change stereoToFun _ (sphereStereoAmbient p x)=stereoToFun _ (sphereStereoAmbient p y) at h
  rw [hinv,hinv] at h
  exact (sphereStereoBasis p).symm.injective h

 def sphereStereoLinear (p : ℕ) : EuclideanSpace ℝ (Fin p) →L[ℝ] Cartesian.AngularAmbient p :=
    ((ℝ ∙ (-(axisDirection p : Cartesian.AngularAmbient p)))ᗮ.subtypeL).comp
      (sphereStereoBasis p).symm.toContinuousLinearEquiv.toContinuousLinearMap

 theorem sphereStereoAmbient_hasFDerivAt_zero (p : ℕ) :
    HasFDerivAt (sphereStereoAmbient p) (sphereStereoLinear p) 0 := by
  have h : HasFDerivAt
      (stereoInvFunAux (-(axisDirection p : Cartesian.AngularAmbient p)) ∘
        (Subtype.val : (ℝ ∙ (-(axisDirection p : Cartesian.AngularAmbient p)))ᗮ → Cartesian.AngularAmbient p))
      (ℝ ∙ (-(axisDirection p : Cartesian.AngularAmbient p)))ᗮ.subtypeL
      ((sphereStereoBasis p).symm 0) := by
    simpa only [map_zero] using hasFDerivAt_stereoInvFunAux_comp_coe (-(axisDirection p : Cartesian.AngularAmbient p))
  exact h.comp 0 (sphereStereoBasis p).symm.toContinuousLinearEquiv.hasFDerivAt

 theorem sphereStereoLinear_inner (p : ℕ) (v w : EuclideanSpace ℝ (Fin p)) :
    inner ℝ (sphereStereoLinear p v) (sphereStereoLinear p w)=inner ℝ v w := by
  change inner ℝ ((sphereStereoBasis p).symm v) ((sphereStereoBasis p).symm w)=_
  exact (sphereStereoBasis p).symm.inner_map_map v w

 theorem sphereStereoAmbient_continuous_fderiv (p : ℕ) :
    Continuous (fderiv ℝ (sphereStereoAmbient p)) :=
    (sphereStereoAmbient_contDiff p).continuous_fderiv (by simp)

#print axioms sphereStereoAmbient_mem
#print axioms sphereStereoAmbient_contDiff
#print axioms sphereStereoChart_contMDiff
#print axioms sphereStereoChart_zero
#print axioms sphereStereoChart_injective
#print axioms sphereStereoAmbient_hasFDerivAt_zero
#print axioms sphereStereoLinear_inner
#print axioms sphereStereoAmbient_continuous_fderiv
end
end RicciVerification.Blowdown
