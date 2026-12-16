module

public import RicciVerification.CompactMetricCoordinates
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Genuine sine-meridian pullback of the compact metric

The maps in this file take values in the canonical product of spheres.
Their derivatives are actual manifold derivatives. The horizontal Hopf
pairing is the restriction of the round pairing to the perpendicular
space of the actual unit circle direction `i*z`.
-/

@[expose] public section

open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section

attribute [local instance] poleDimension hopfDimension angularDimension

abbrev MeridianBase (m : ℕ) := ℝ × HopfSphere m
abbrev meridianBaseModel (m : ℕ) := 𝓘(ℝ, ℝ).prod (𝓡 (2 * m + 1))
abbrev MeridianDomain (p m : ℕ) := MeridianBase m × Cartesian.RoundSphere p
abbrev meridianModel (p m : ℕ) := (meridianBaseModel m).prod (𝓡 p)

def meridianCoordinates {p m : ℕ} (a : MeridianDomain p m) :
    ℝ × Cartesian.AngularAmbient p := (a.1.1, a.2)

theorem meridianCoordinates_contMDiff (p m : ℕ) :
    ContMDiff (meridianModel p m) 𝓘(ℝ, ℝ × Cartesian.AngularAmbient p) ∞
      (@meridianCoordinates p m) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk_space
    (contMDiff_coe_sphere.comp contMDiff_snd)

def meridianSphereMap {p m : ℕ} (S : ℝ) (a : MeridianDomain p m) : Manifold p m :=
  (latitudeSphere S (a.1.1, a.2), a.1.2)

theorem meridianSphereMap_contMDiff (p m : ℕ) (S : ℝ) :
    ContMDiff (meridianModel p m) (model p m) ∞ (@meridianSphereMap p m S) := by
  have hlat : ContMDiff (meridianModel p m) (latitudeModel p) ∞
      (fun a : MeridianDomain p m => (a.1.1, a.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  exact ((latitudeSphere_contMDiff p S).comp hlat).prodMk
    (contMDiff_snd.comp contMDiff_fst)

def meridianAmbientMap {p m : ℕ} (S : ℝ) (a : MeridianDomain p m) : Ambient p m :=
  (latitudeMap S (meridianCoordinates a), (a.1.2 : HopfAmbient m))

theorem meridianAmbientMap_eq_inclusion {p m : ℕ} (S : ℝ) :
    @meridianAmbientMap p m S = inclusion ∘ meridianSphereMap S := rfl

theorem meridianAmbientMap_contMDiff (p m : ℕ) (S : ℝ) :
    ContMDiff (meridianModel p m) 𝓘(ℝ, Ambient p m) ∞ (@meridianAmbientMap p m S) :=
  (inclusion_contMDiff p m).comp (meridianSphereMap_contMDiff p m S)

def hopfInclusionTangent {m : ℕ} (z : HopfSphere m) :
    TangentSpace (𝓡 (2 * m + 1)) z →L[ℝ] HopfAmbient m :=
  mvfderiv (𝓡 (2 * m + 1)) (Subtype.val : HopfSphere m → HopfAmbient m) z

def hopfOneForm {m : ℕ} (z : HopfSphere m)
    (v : TangentSpace (𝓡 (2 * m + 1)) z) : ℝ :=
  inner ℝ (Complex.I • (z : HopfAmbient m)) (hopfInclusionTangent z v)

def hopfHorizontalForm {m : ℕ} (z : HopfSphere m)
    (v w : TangentSpace (𝓡 (2 * m + 1)) z) : ℝ :=
  inner ℝ (hopfInclusionTangent z v) (hopfInclusionTangent z w) -
    hopfOneForm z v * hopfOneForm z w

theorem hopfOneForm_eq_source {m : ℕ} (z : HopfSphere m)
    (v : TangentSpace (𝓡 (2 * m + 1)) z) :
    hopfOneForm z v = (inner ℂ (z : HopfAmbient m) (hopfInclusionTangent z v)).im := by
  exact η_eq_im_complexInner ((0 : PoleAmbient 0), (z : HopfAmbient m))
    ((0 : PoleAmbient 0), hopfInclusionTangent z v)

theorem meridianCoordinates_mvfderiv {p m : ℕ} (a : MeridianDomain p m)
    (v : TangentSpace (meridianModel p m) a) :
    mvfderiv (meridianModel p m) meridianCoordinates a v =
      (v.1.1, Cartesian.sphereInclusionTangent a.2 v.2) := by
  have hR : MDifferentiableAt (meridianModel p m) 𝓘(ℝ, ℝ)
      (fun a : MeridianDomain p m => a.1.1) a :=
    (contMDiff_fst.comp contMDiff_fst (n := (1 : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hU : MDifferentiableAt (meridianModel p m) 𝓘(ℝ, Cartesian.AngularAmbient p)
      (fun a : MeridianDomain p m => (a.2 : Cartesian.AngularAmbient p)) a :=
    ((contMDiff_coe_sphere (n := p) (m := 1)).comp contMDiff_snd).mdifferentiableAt one_ne_zero
  have hpair : mvfderiv (meridianModel p m) meridianCoordinates a v =
      (mvfderiv (meridianModel p m) (fun a : MeridianDomain p m => a.1.1) a v,
        mvfderiv (meridianModel p m)
          (fun a : MeridianDomain p m => (a.2 : Cartesian.AngularAmbient p)) a v) := by
    convert! hR.mvfderiv_prodMk_apply hU v using 1
  have hr : mvfderiv (meridianModel p m) (fun a : MeridianDomain p m => a.1.1) a v =
      v.1.1 := by
    change mvfderiv (meridianModel p m)
      ((Prod.fst : MeridianBase m → ℝ) ∘ Prod.fst) a v = _
    rw [TauCeti.mvfderiv_comp_fst_apply]
    change mfderiv (meridianBaseModel m) 𝓘(ℝ, ℝ) Prod.fst a.1 v.1 = _
    rw [mfderiv_fst]
    rfl
  have hu : mvfderiv (meridianModel p m)
      (fun a : MeridianDomain p m => (a.2 : Cartesian.AngularAmbient p)) a v =
        Cartesian.sphereInclusionTangent a.2 v.2 := by
    change mvfderiv (meridianModel p m)
      ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a v = _
    rw [TauCeti.mvfderiv_comp_snd_apply]
    rfl
  rw [hpair, hr, hu]

theorem meridianAmbientMap_mvfderiv {p m : ℕ} (S : ℝ) (a : MeridianDomain p m)
    (v : TangentSpace (meridianModel p m) a) :
    mvfderiv (meridianModel p m) (meridianAmbientMap S) a v =
      (latitudeDerivative S a.1.1 (a.2 : Cartesian.AngularAmbient p)
        (v.1.1, Cartesian.sphereInclusionTangent a.2 v.2),
        hopfInclusionTangent a.1.2 v.1.2) := by
  have hc := (meridianCoordinates_contMDiff p m).mdifferentiableAt (x := a) (by simp)
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ × Cartesian.AngularAmbient p) 𝓘(ℝ, PoleAmbient p)
      (latitudeMap S) (meridianCoordinates a) :=
    (latitudeMap_hasFDerivAt S a.1.1 (a.2 : Cartesian.AngularAmbient p)).differentiableAt.mdifferentiableAt
  have hh : MDifferentiableAt (meridianModel p m) 𝓘(ℝ, HopfAmbient m)
      (fun a : MeridianDomain p m => (a.1.2 : HopfAmbient m)) a :=
    (((contMDiff_coe_sphere (n := 2 * m + 1) (m := 1)).comp contMDiff_snd).comp
      contMDiff_fst).mdifferentiableAt one_ne_zero
  have hpair : mvfderiv (meridianModel p m) (meridianAmbientMap S) a v =
      (mvfderiv (meridianModel p m) (latitudeMap S ∘ meridianCoordinates) a v,
        mvfderiv (meridianModel p m)
          (fun a : MeridianDomain p m => (a.1.2 : HopfAmbient m)) a v) := by
    convert! (hl.comp a hc).mvfderiv_prodMk_apply hh v using 1
  have hlat : mvfderiv (meridianModel p m) (latitudeMap S ∘ meridianCoordinates) a v =
      latitudeDerivative S a.1.1 (a.2 : Cartesian.AngularAmbient p)
        (v.1.1, Cartesian.sphereInclusionTangent a.2 v.2) := by
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := @meridianCoordinates p m) (x := a)
      (latitudeMap_hasFDerivAt S a.1.1 (a.2 : Cartesian.AngularAmbient p)).differentiableAt hc,
      latitudeMap_fderiv, meridianCoordinates_mvfderiv]
    rfl
  have hhopf : mvfderiv (meridianModel p m)
      (fun a : MeridianDomain p m => (a.1.2 : HopfAmbient m)) a v =
        hopfInclusionTangent a.1.2 v.1.2 := by
    change mvfderiv (meridianModel p m)
      (((Subtype.val : HopfSphere m → HopfAmbient m) ∘ Prod.snd) ∘ Prod.fst) a v = _
    rw [TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply]
    rfl
  rw [hpair, hlat, hhopf]

theorem angularTangent_inner_radial {p : ℕ} (u : Cartesian.RoundSphere p)
    (v : TangentSpace (𝓡 p) u) :
    inner ℝ (u : Cartesian.AngularAmbient p) (Cartesian.sphereInclusionTangent u v) = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := p) u]
  exact ⟨v, rfl⟩

theorem meridianAmbientMap_tensor_pairing {p m : ℕ} {S : ℝ} (hS : S ≠ 0)
    (a : MeridianDomain p m) (v w : TangentSpace (meridianModel p m) a) :
    tensor S (meridianAmbientMap S a)
      (mvfderiv (meridianModel p m) (meridianAmbientMap S) a v)
      (mvfderiv (meridianModel p m) (meridianAmbientMap S) a w) =
      v.1.1 * w.1.1 + paperF (meridianRadius S a.1.1) ^ 2 *
        Cartesian.roundBilinearForm a.2 v.2 w.2 +
      (paperA (meridianRadius S a.1.1) ^ 2 / κ S) *
        hopfHorizontalForm a.1.2 v.1.2 w.1.2 +
      ((paperB (meridianRadius S a.1.1) + κ S) ^ 2 / (4 * κ S ^ 2)) *
        (hopfOneForm a.1.2 v.1.2 * hopfOneForm a.1.2 w.1.2) := by
  have hsplit := tensor_on_spheres S (meridianSphereMap S a)
    (mvfderiv (meridianModel p m) (meridianAmbientMap S) a v)
    (mvfderiv (meridianModel p m) (meridianAmbientMap S) a w)
  change tensor S (meridianAmbientMap S a) _ _ = _ at hsplit
  rw [hsplit, meridianAmbientMap_mvfderiv, meridianAmbientMap_mvfderiv]
  have hp := latitudeDerivative_pole_pairing hS a.1.1 v.1.1 w.1.1 a.2
    (a.1.2 : HopfAmbient m) (Cartesian.sphereInclusionTangent a.2 v.2)
    (Cartesian.sphereInclusionTangent a.2 w.2)
    (angularTangent_inner_radial a.2 v.2) (angularTangent_inner_radial a.2 w.2)
  dsimp only [inclusion, meridianSphereMap, latitudeSphere]
  rw [hp]
  simp only [αSquared, βSquared,
    A_latitudeMap, B_latitudeMap, η_apply, hopfHorizontalForm, hopfOneForm,
    Cartesian.roundBilinearForm, ContinuousLinearMap.bilinearComp_apply]
  rfl

/-- Equation (5.1) for the actual constructed compact metric, pulled back by
the actual sine-meridian map. The angular factors are genuine native sphere
tangents, and the differential is the actual manifold differential. -/
theorem riemannianMetric_meridian_pullback {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (a : MeridianDomain p m) (v w : TangentSpace (meridianModel p m) a) :
    (riemannianMetric p m S hS).inner (meridianSphereMap S a)
      (mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a v)
      (mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a w) =
      v.1.1 * w.1.1 + paperF (meridianRadius S a.1.1) ^ 2 *
        Cartesian.roundBilinearForm a.2 v.2 w.2 +
      (paperA (meridianRadius S a.1.1) ^ 2 / κ S) *
        hopfHorizontalForm a.1.2 v.1.2 w.1.2 +
      ((paperB (meridianRadius S a.1.1) + κ S) ^ 2 / (4 * κ S ^ 2)) *
        (hopfOneForm a.1.2 v.1.2 * hopfOneForm a.1.2 w.1.2) := by
  rw [riemannianMetric_inner]
  have hdiff := (meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := a) (by simp)
  have hinc := (inclusion_contMDiff p m).mdifferentiableAt
    (x := meridianSphereMap S a) (by simp)
  have hv := mvfderiv_comp_apply a hinc hdiff v
  have hw := mvfderiv_comp_apply a hinc hdiff w
  rw [← hv, ← hw]
  exact meridianAmbientMap_tensor_pairing hS.ne' a v w

#print axioms meridianSphereMap_contMDiff
#print axioms meridianCoordinates_mvfderiv
#print axioms meridianAmbientMap_mvfderiv
#print axioms hopfOneForm_eq_source
#print axioms meridianAmbientMap_tensor_pairing
#print axioms riemannianMetric_meridian_pullback

end
end RicciVerification.Compact
