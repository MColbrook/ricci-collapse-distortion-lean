module

public import RicciVerification.EuclideanPolar
public import RicciVerification.PoleBlowup
import Mathlib.Tactic.Ring

/-! Actual polar-coordinate differential identity for the smooth Cartesian
pole map. It relates the genuine Frechet derivative to the exact sine
meridian derivative, including negative meridian parameters in the value
identity. No tensor identity or convergence conclusion is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.angularDimension

 def poleMap {p : ℕ} (S : ℝ) (x : Cartesian.AngularAmbient p) : Compact.PoleAmbient p :=
    PoleRegularity.poleAmbient p (S⁻¹,x)

 theorem poleMap_contDiff (p : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@poleMap p S) :=
    (PoleRegularity.poleAmbient_contDiff p).comp (contDiff_const.prodMk contDiff_id)

 def latitudeCoordinates {p : ℕ} (a : Compact.LatitudeDomain p) : ℝ × Cartesian.AngularAmbient p :=
    (a.1,(a.2 : Cartesian.AngularAmbient p))

 theorem latitudeCoordinates_contMDiff (p : ℕ) :
    ContMDiff (Compact.latitudeModel p) 𝓘(ℝ,ℝ × Cartesian.AngularAmbient p) ∞
      (@latitudeCoordinates p) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

 theorem latitudeCoordinates_mvfderiv {p : ℕ} (a : Compact.LatitudeDomain p)
    (v : TangentSpace (Compact.latitudeModel p) a) :
    mvfderiv (Compact.latitudeModel p) latitudeCoordinates a v =
      (v.1,Cartesian.sphereInclusionTangent a.2 v.2) := by
  have hR : MDifferentiableAt (Compact.latitudeModel p) 𝓘(ℝ,ℝ) Prod.fst a :=
    (contMDiff_fst (n := (1 : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hU : MDifferentiableAt (Compact.latitudeModel p) 𝓘(ℝ,Cartesian.AngularAmbient p)
      ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a :=
    ((contMDiff_coe_sphere (n := p) (m := 1)).comp contMDiff_snd).mdifferentiableAt one_ne_zero
  have hp : mvfderiv (Compact.latitudeModel p) latitudeCoordinates a v =
      (mvfderiv (Compact.latitudeModel p) (Prod.fst : Compact.LatitudeDomain p → ℝ) a v,
        mvfderiv (Compact.latitudeModel p)
          ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a v) := by
    change mfderiv (Compact.latitudeModel p) 𝓘(ℝ,ℝ × Cartesian.AngularAmbient p)
      (fun a : Compact.LatitudeDomain p =>
        ((Prod.fst : Compact.LatitudeDomain p → ℝ) a,
          ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a)) a v =
      (mfderiv (Compact.latitudeModel p) 𝓘(ℝ,ℝ) Prod.fst a v,
        mfderiv (Compact.latitudeModel p) 𝓘(ℝ,Cartesian.AngularAmbient p)
          ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a v)
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod,mfderiv_prodMk hR hU]
    rfl
  have hr : mvfderiv (Compact.latitudeModel p) (Prod.fst : Compact.LatitudeDomain p → ℝ) a v = v.1 := by
    change mfderiv (Compact.latitudeModel p) 𝓘(ℝ,ℝ) Prod.fst a v = v.1
    rw [mfderiv_fst]
    rfl
  rw [hp,hr,TauCeti.mvfderiv_comp_snd_apply]
  rfl

 theorem poleMap_polar {p : ℕ} (S : ℝ) (a : Compact.LatitudeDomain p) :
    poleMap S (euclideanPolar a) = Compact.latitudeMap S (latitudeCoordinates a) := by
  have harg : PoleRegularity.argument (S⁻¹,a.1 • (a.2 : Cartesian.AngularAmbient p)) =
      (S⁻¹*a.1)^2 := by
    simp only [PoleRegularity.argument,norm_smul,Real.norm_eq_abs,Cartesian.unitSphere_norm,
      mul_one,mul_pow,sq_abs]
  dsimp only [poleMap,euclideanPolar,PoleRegularity.poleAmbient,Compact.latitudeMap,
    Compact.θ,latitudeCoordinates]
  apply congrArg (Compact.poleAssemble p)
  apply Prod.ext
  · rw [harg,PoleRegularity.chi_sq]
  · simp only [PoleRegularity.radialScale,harg,PoleRegularity.sigma_sq,smul_smul]
    congr 1
    calc
      S⁻¹*Real.sinc (S⁻¹*a.1)*a.1 = (S⁻¹*a.1)*Real.sinc (S⁻¹*a.1) := by ring
      _ = Real.sin (S⁻¹*a.1) := PoleRegularity.real_mul_sinc _

 theorem poleMap_polar_mvfderiv {p : ℕ} (S : ℝ) (a : Compact.LatitudeDomain p)
    (v : TangentSpace (Compact.latitudeModel p) a) :
    fderiv ℝ (poleMap S) (euclideanPolar a)
      (mvfderiv (Compact.latitudeModel p) euclideanPolar a v) =
      Compact.latitudeDerivative S a.1 (a.2 : Cartesian.AngularAmbient p)
        (v.1,Cartesian.sphereInclusionTangent a.2 v.2) := by
  have hp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := @euclideanPolar p) (φ := @poleMap p S) (x := a)
    ((poleMap_contDiff p S).differentiable (by simp) (euclideanPolar a))
    ((euclideanPolar_contMDiff p).mdifferentiableAt (by simp)) v
  have hl := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := @latitudeCoordinates p) (φ := @Compact.latitudeMap p S) (x := a)
    (Compact.latitudeMap_hasFDerivAt S a.1 (a.2 : Cartesian.AngularAmbient p)).differentiableAt
    ((latitudeCoordinates_contMDiff p).mdifferentiableAt (by simp)) v
  have he : @poleMap p S ∘ euclideanPolar = Compact.latitudeMap S ∘ latitudeCoordinates :=
    funext (poleMap_polar S)
  rw [he] at hp
  rw [Compact.latitudeMap_fderiv,latitudeCoordinates_mvfderiv] at hl
  exact hp.symm.trans hl

#print axioms poleMap_polar
#print axioms latitudeCoordinates_mvfderiv
#print axioms poleMap_polar_mvfderiv

end
end RicciVerification.Pointed
