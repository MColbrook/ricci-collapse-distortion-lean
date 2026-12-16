module

public import RicciVerification.SphereStereographicMetric
import Mathlib.Tactic.Ring

/-! Actual scaled stereographic sphere charts and their exact round
pullback energy. The scaling is applied to the genuine smooth chart;
the native manifold differential retains both copies of the scale.
All identities follow from the proved actual derivative and canonical
chain rules, with no distance or metric-limit hypothesis. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section
local instance scaledStereoSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 def scaledSphereStereoChart (p : ℕ) (η : ℝ) (w : EuclideanSpace ℝ (Fin p)) : Cartesian.RoundSphere p :=
    sphereStereoChart p (η • w)

 theorem scaledSphereStereoChart_contMDiff (p : ℕ) (η : ℝ) :
    ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) ∞ (scaledSphereStereoChart p η) :=
    (sphereStereoChart_contMDiff p).comp ((η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).contDiff.contMDiff)

 theorem scaledSphereStereoChart_zero (p : ℕ) (η : ℝ) :
    scaledSphereStereoChart p η 0=axisDirection p := by
  rw [scaledSphereStereoChart,smul_zero,sphereStereoChart_zero]

 theorem scaledSphereStereoChart_injective (p : ℕ) {η : ℝ} (hη : η≠0) :
    Function.Injective (scaledSphereStereoChart p η) := by
  intro x y he
  have hs := sphereStereoChart_injective p he
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin p) => η⁻¹ • w) hs
  simpa only [smul_smul,inv_mul_cancel₀ hη,one_smul] using h

 theorem scaledSphereStereoAmbient_fderiv (p : ℕ) (η : ℝ) (w v : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (fun z => sphereStereoAmbient p (η • z)) w v=
      η • fderiv ℝ (sphereStereoAmbient p) (η • w) v := by
  let S : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))
  have hd := ((sphereStereoAmbient_contDiff p).differentiable (by simp)).differentiableAt (x := S w)
  have h := hd.hasFDerivAt.comp w S.hasFDerivAt
  have he : fderiv ℝ (sphereStereoAmbient p ∘ S) w=
      (fderiv ℝ (sphereStereoAmbient p) (S w)).comp S := h.fderiv
  have hv := congrArg (fun L => L v) he
  change fderiv ℝ (fun z => sphereStereoAmbient p (η • z)) w v=
    fderiv ℝ (sphereStereoAmbient p) (η • w) (η • v) at hv
  rw [map_smul] at hv
  exact hv

 theorem scaledSphereStereoChart_inclusion_mfderiv (p : ℕ) (η : ℝ) (w : EuclideanSpace ℝ (Fin p))
    (v : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) w) :
    Cartesian.sphereInclusionTangent (scaledSphereStereoChart p η w)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (scaledSphereStereoChart p η) w v)=
        η • fderiv ℝ (sphereStereoAmbient p) (η • w) (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v) := by
  have hU : MDifferentiableAt (𝓡 p) 𝓘(ℝ,Cartesian.AngularAmbient p)
      (Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) (scaledSphereStereoChart p η w) :=
    (contMDiff_coe_sphere (n := p) (m := 1)).mdifferentiableAt one_ne_zero
  have hF := (scaledSphereStereoChart_contMDiff p η).mdifferentiableAt (x := w) (by simp)
  have he := mvfderiv_comp_apply w hU hF v
  change mvfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (fun z => sphereStereoAmbient p (η • z)) w v=
    Cartesian.sphereInclusionTangent (scaledSphereStereoChart p η w)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (scaledSphereStereoChart p η) w v) at he
  rw [TauCeti.mvfderiv_eq_fderiv_apply,scaledSphereStereoAmbient_fderiv] at he
  exact he.symm

 theorem scaledSphereStereoChart_round_pairing (p : ℕ) (η : ℝ) (w : EuclideanSpace ℝ (Fin p))
    (v v' : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) w) :
    Cartesian.roundBilinearForm (scaledSphereStereoChart p η w)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (scaledSphereStereoChart p η) w v)
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin p)) (𝓡 p) (scaledSphereStereoChart p η) w v')=
        η^2*sphereStereoTensor p (η • w) (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v') := by
  change inner ℝ (Cartesian.sphereInclusionTangent _ _) (Cartesian.sphereInclusionTangent _ _)=_
  rw [scaledSphereStereoChart_inclusion_mfderiv,scaledSphereStereoChart_inclusion_mfderiv,
    real_inner_smul_left,real_inner_smul_right]
  change η*(η*(sphereStereoTensor p (η • w)
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v) (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v')))=
      η^2*(sphereStereoTensor p (η • w)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v) (NormedSpace.fromTangentSpace (𝕜 := ℝ) w v'))
  ring

#print axioms scaledSphereStereoChart_contMDiff
#print axioms scaledSphereStereoChart_zero
#print axioms scaledSphereStereoChart_injective
#print axioms scaledSphereStereoAmbient_fderiv
#print axioms scaledSphereStereoChart_inclusion_mfderiv
#print axioms scaledSphereStereoChart_round_pairing
end
end RicciVerification.Blowdown
