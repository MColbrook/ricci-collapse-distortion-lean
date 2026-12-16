module

public import RicciVerification.ComparisonMetric
public import RicciVerification.ComparisonScalarBounds
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import Mathlib.Tactic.Ring

/-! Genuine warped-sphere coordinates of the comparison first factor.
The canonical positive-open-interval warped metric is proved to be the
actual pullback of the global smooth pole metric. No isometry is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.angularDimension

abbrev PolePolar (S : ℝ) (p : ℕ) := Compact.meridianInterval S × Cartesian.RoundSphere p
abbrev polePolarModel (p : ℕ) := 𝓘(ℝ, ℝ).prod (𝓡 p)

def poleCoordinates {S : ℝ} {p : ℕ} (a : PolePolar S p) : ℝ × Cartesian.AngularAmbient p :=
  ((a.1 : ℝ), (a.2 : Cartesian.AngularAmbient p))

theorem poleCoordinates_contMDiff (S : ℝ) (p : ℕ) :
    ContMDiff (polePolarModel p) 𝓘(ℝ, ℝ × Cartesian.AngularAmbient p) ∞ (@poleCoordinates S p) :=
  (contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space
    (contMDiff_coe_sphere.comp contMDiff_snd)

theorem poleCoordinates_mvfderiv {S : ℝ} {p : ℕ} (a : PolePolar S p)
    (v : TangentSpace (polePolarModel p) a) :
    mvfderiv (polePolarModel p) poleCoordinates a v =
      (v.1, Cartesian.sphereInclusionTangent a.2 v.2) := by
  have hr : MDifferentiableAt (polePolarModel p) 𝓘(ℝ, ℝ)
      (fun a : PolePolar S p => (a.1 : ℝ)) a :=
    (contMDiff_subtypeVal.comp contMDiff_fst (n := 1)).mdifferentiableAt one_ne_zero
  have hu : MDifferentiableAt (polePolarModel p) 𝓘(ℝ, Cartesian.AngularAmbient p)
      (fun a : PolePolar S p => (a.2 : Cartesian.AngularAmbient p)) a :=
    ((contMDiff_coe_sphere (n := p) (m := 1)).comp contMDiff_snd).mdifferentiableAt one_ne_zero
  change mvfderiv (polePolarModel p) (fun a : PolePolar S p =>
    ((a.1 : ℝ), (a.2 : Cartesian.AngularAmbient p))) a v = _
  rw [hr.mvfderiv_prodMk_apply hu]
  apply Prod.ext
  · change mvfderiv (polePolarModel p) (Subtype.val ∘ Prod.fst) a v = v.1
    rw [TauCeti.mvfderiv_comp_fst_apply]
    exact mvfderiv_subtype_val_apply a.1 v.1
  · change mvfderiv (polePolarModel p)
      ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a v = _
    rw [TauCeti.mvfderiv_comp_snd_apply]
    rfl

def poleMap {S : ℝ} {p : ℕ} (a : PolePolar S p) : PoleSphere p :=
  Compact.latitudeSphere S ((a.1 : ℝ), a.2)

theorem poleMap_contMDiff (S : ℝ) (p : ℕ) :
    ContMDiff (polePolarModel p) (𝓡 (p+1)) ∞ (@poleMap S p) :=
  (Compact.latitudeSphere_contMDiff p S).comp
    ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)

def poleAmbientMap {S : ℝ} {p : ℕ} (a : PolePolar S p) : PoleAmbient p :=
  Compact.latitudeMap S (poleCoordinates a)

theorem poleAmbientMap_eq_inclusion {S : ℝ} {p : ℕ} :
    (@poleAmbientMap S p) = (Subtype.val : PoleSphere p → PoleAmbient p) ∘ poleMap := rfl

theorem poleAmbientMap_mvfderiv {S : ℝ} {p : ℕ} (a : PolePolar S p)
    (v : TangentSpace (polePolarModel p) a) :
    mvfderiv (polePolarModel p) poleAmbientMap a v =
      Compact.latitudeDerivative S a.1 (a.2 : Cartesian.AngularAmbient p)
        (v.1, Cartesian.sphereInclusionTangent a.2 v.2) := by
  have hc := (poleCoordinates_contMDiff S p).mdifferentiableAt (x := a) (by simp)
  change mvfderiv (polePolarModel p) (Compact.latitudeMap S ∘ poleCoordinates) a v = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := @poleCoordinates S p) (x := a)
    (Compact.latitudeMap_hasFDerivAt S a.1 (a.2 : Cartesian.AngularAmbient p)).differentiableAt hc,
    Compact.latitudeMap_fderiv, poleCoordinates_mvfderiv]
  rfl

theorem poleMap_injective_mfderiv {S : ℝ} {p : ℕ} (hS : 0 < S) (a : PolePolar S p) :
    Function.Injective (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a) := by
  have hmap := (poleMap_contMDiff S p).mdifferentiableAt (x := a) (by simp)
  have hinc := (contMDiff_coe_sphere (n := p+1) (m := 1)).mdifferentiableAt
    (x := poleMap a) one_ne_zero
  have hker : ∀ v : TangentSpace (polePolarModel p) a,
      mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a v = 0 → v = 0 := by
    intro v hv
    have hcomp := mvfderiv_comp_apply a hinc hmap v
    have hz : mvfderiv (polePolarModel p) poleAmbientMap a v = 0 := by
      rw [poleAmbientMap_eq_inclusion, hcomp, hv, map_zero]
    rw [poleAmbientMap_mvfderiv] at hz
    have h := Compact.latitudeDerivative_kernel hS.ne'
      (Compact.meridian_sin_pos hS a.1.property).ne'
      (a.2 : Cartesian.AngularAmbient p) (Cartesian.sphereInclusionTangent a.2 v.2) hz
    have hv2 : v.2 = 0 := by
      apply injective_mvfderiv_subtypeVal_sphere (n := p) a.2
      simpa only [Cartesian.sphereInclusionTangent, map_zero] using h.2
    exact Prod.ext h.1 hv2
  intro v w h
  have hz : mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a (v-w) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (hker (v-w) hz)

theorem poleMap_isInvertible {S : ℝ} {p : ℕ} (hS : 0 < S) (a : PolePolar S p) :
    (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a).IsInvertible := by
  let L := mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a
  have hi : Function.Injective L := poleMap_injective_mfderiv hS a
  have hdim : Module.finrank ℝ (TangentSpace (polePolarModel p) a) =
      Module.finrank ℝ (TangentSpace (𝓡 (p+1)) (poleMap a)) := by
    simp [TangentSpace, polePolarModel]
    omega
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- Actual pullback pairing of the global first-factor metric. -/
theorem poleMetric_polar_pairing {S : ℝ} {p : ℕ} (hS : 0 < S) (a : PolePolar S p)
    (v w : TangentSpace (polePolarModel p) a) :
    (poleMetric p S hS).inner (poleMap a)
      (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a v)
      (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a w) =
      v.1 * w.1 + (profile S a.1)^2 * Cartesian.roundBilinearForm a.2 v.2 w.2 := by
  rw [poleMetric_inner, poleTensor_apply]
  have hmap := (poleMap_contMDiff S p).mdifferentiableAt (x := a) (by simp)
  have hinc := (contMDiff_coe_sphere (n := p+1) (m := 1)).mdifferentiableAt
    (x := poleMap a) one_ne_zero
  have hv := mvfderiv_comp_apply a hinc hmap v
  have hw := mvfderiv_comp_apply a hinc hmap w
  rw [← hv, ← hw, ← poleAmbientMap_eq_inclusion, poleAmbientMap_mvfderiv, poleAmbientMap_mvfderiv]
  exact Compact.latitudeDerivative_pole_pairing hS.ne' a.1 v.1 w.1 a.2
    (0 : Compact.HopfAmbient 0) (Cartesian.sphereInclusionTangent a.2 v.2)
    (Cartesian.sphereInclusionTangent a.2 w.2)
    (Compact.angularTangent_inner_radial a.2 v.2) (Compact.angularTangent_inner_radial a.2 w.2)

def poleWarpMetric (p : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (polePolarModel p) ∞ (ℝ × EuclideanSpace ℝ (Fin p))
      (fun a : PolePolar S p => TangentSpace (polePolarModel p) a) :=
  (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
    (Compact.meridianInterval S)).warpedProdTangentSpace
      (fun r => profile S r) ((profile_contDiff S).contMDiff.comp contMDiff_subtypeVal)
      (fun r => (profile_pos hS r.property).ne') (Cartesian.roundMetric p)

theorem poleWarpMetric_inner {S : ℝ} {p : ℕ} (hS : 0 < S) (a : PolePolar S p)
    (v w : TangentSpace (polePolarModel p) a) :
    (poleWarpMetric p S hS).inner a v w =
      v.1*w.1 + (profile S a.1)^2 * Cartesian.roundBilinearForm a.2 v.2 w.2 := by
  rw [poleWarpMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply, Cartesian.roundMetric_inner,
    ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner, TauCeti.riemannianMetricVectorSpace_inner,
    tangentSpaceOpenEquiv_apply, Real.inner_apply]
  rfl

/-- Equality of actual smooth metric objects, not an assumed isometry. -/
theorem poleMetric_pullback_eq {S : ℝ} {p : ℕ} (hS : 0 < S) :
    (poleMetric p S hS).pullback poleMap (by simpa using poleMap_contMDiff S p)
      (poleMap_injective_mfderiv hS) = poleWarpMetric p S hS := by
  apply ContMDiffRiemannianMetric.ext
  intro a v w
  rw [ContMDiffRiemannianMetric.pullback_inner, poleMetric_polar_pairing, poleWarpMetric_inner]

end
end RicciVerification.Comparison
