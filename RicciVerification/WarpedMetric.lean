module

public import RicciVerification.PolarCharts
public import RicciVerification.ReducedMetric
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# The genuine warped-product metric in polar coordinates

The base metric below is the actual pullback of the constructed Cartesian
metric with `p=0`, through positive radial coordinates. The angular metric
is Tau Ceti's induced round metric on Mathlib's standard sphere. The warp
is exactly the paper's `f`, on the positive-radius domain where it is
nonzero. No curvature identity is assumed in these constructions.

The pullback, round-sphere, and warped-product constructors are reused from
TauCeti, commit c7c4564a2d2b8569c6b0b754ab2de02515355909,
copyright 2026 The Tau Ceti contributors, Apache-2.0. Their source is an
explicit pinned dependency of the modern geometry checking project.
-/

@[expose] public section

open scoped BigOperators ContDiff Manifold Topology
open Bundle TauCeti.Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace RicciVerification.Cartesian

noncomputable section

local instance warpedSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (AngularAmbient p) = p + 1) := ⟨by simp [AngularAmbient]⟩

/-- The coordinate linear equivalence from a scalar radius and Heisenberg
coordinates to the `p=0` Cartesian model. -/
def warpedBaseLinear (m : ℕ) : (ℝ × GroupCoordinates m) ≃L[ℝ] Reduced.Space m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => ((fun _ => a.1), a.2)
      invFun := fun q => (q.1 0, q.2)
      left_inv := fun _ => rfl
      right_inv := by
        intro q
        apply Prod.ext
        · funext i
          have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
          subst i
          rfl
        · rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def warpedBaseAmbient {m : ℕ} (a : WarpedBase m) : ℝ × GroupCoordinates m :=
  (a.1, a.2)

/-- The genuine inclusion of the positive-radial base into the previously
constructed global radial-Heisenberg Cartesian manifold. -/
def warpedBaseToReduced {m : ℕ} (a : WarpedBase m) : Reduced.Space m :=
  warpedBaseLinear m (warpedBaseAmbient a)

theorem warpedBaseAmbient_contMDiff (m : ℕ) :
    ContMDiff (warpedBaseModel m) 𝓘(ℝ, ℝ × GroupCoordinates m) ∞
      (@warpedBaseAmbient m) := by
  have hr : ContMDiff (warpedBaseModel m) 𝓘(ℝ, ℝ) ∞
      (fun a : WarpedBase m => (a.1 : ℝ)) := contMDiff_subtype_val.comp contMDiff_fst
  have hh : ContMDiff (warpedBaseModel m) 𝓘(ℝ, GroupCoordinates m) ∞
      (fun a : WarpedBase m => a.2) := contMDiff_snd
  exact hr.prodMk_space hh

theorem warpedBaseToReduced_contMDiff (m : ℕ) :
    ContMDiff (warpedBaseModel m) 𝓘(ℝ, Reduced.Space m) ∞
      (@warpedBaseToReduced m) :=
  (warpedBaseLinear m).contDiff.contMDiff.comp (warpedBaseAmbient_contMDiff m)

theorem warpedBaseAmbient_mvfderiv {m : ℕ} (a : WarpedBase m)
    (v : TangentSpace (warpedBaseModel m) a) :
    mvfderiv (warpedBaseModel m) warpedBaseAmbient a v = v := by
  have hr : MDifferentiableAt (warpedBaseModel m) 𝓘(ℝ, ℝ)
      (fun a : WarpedBase m => (a.1 : ℝ)) a :=
    (contMDiff_subtype_val.comp contMDiff_fst (n := 1)).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (warpedBaseModel m) 𝓘(ℝ, GroupCoordinates m)
      (fun a : WarpedBase m => a.2) a := mdifferentiableAt_snd
  change mvfderiv (warpedBaseModel m) (fun a : WarpedBase m => ((a.1 : ℝ), a.2)) a v = _
  rw [hr.mvfderiv_prodMk_apply hh]
  apply Prod.ext
  · change mvfderiv (warpedBaseModel m) (Subtype.val ∘ Prod.fst) a v = v.1
    rw [mvfderiv_comp_apply a
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) mdifferentiableAt_fst,
      mfderiv_fst]
    exact mvfderiv_subtype_val_apply a.1 v.1
  · change mfderiv (warpedBaseModel m) 𝓘(ℝ, GroupCoordinates m) Prod.snd a v = v.2
    rw [mfderiv_snd]
    rfl

theorem warpedBaseToReduced_mvfderiv {m : ℕ} (a : WarpedBase m)
    (v : TangentSpace (warpedBaseModel m) a) :
    mvfderiv (warpedBaseModel m) warpedBaseToReduced a v = warpedBaseLinear m v := by
  change mvfderiv (warpedBaseModel m)
    ((warpedBaseLinear m).toContinuousLinearMap ∘ warpedBaseAmbient) a v = _
  rw [(warpedBaseLinear m).toContinuousLinearMap.mvfderiv_comp_apply
    ((warpedBaseAmbient_contMDiff m).mdifferentiableAt (by simp)) v,
    warpedBaseAmbient_mvfderiv]
  rfl

theorem warpedBaseToReduced_injective_mfderiv {m : ℕ} (a : WarpedBase m) :
    Function.Injective
      (mfderiv (warpedBaseModel m) 𝓘(ℝ, Reduced.Space m) warpedBaseToReduced a) := by
  apply TauCeti.injective_mvfderiv_iff.mp
  intro v w hvw
  rw [warpedBaseToReduced_mvfderiv, warpedBaseToReduced_mvfderiv] at hvw
  exact (warpedBaseLinear m).injective hvw

theorem warpedBaseToReduced_isInvertible {m : ℕ} (a : WarpedBase m) :
    (mfderiv (warpedBaseModel m) 𝓘(ℝ, Reduced.Space m) warpedBaseToReduced a).IsInvertible := by
  refine ⟨warpedBaseLinear m, ?_⟩
  ext v
  exact (warpedBaseToReduced_mvfderiv a v).symm

/-- The actual smooth positive base metric, pulled back from the global
constructed metric. -/
def warpedBaseMetric (m : ℕ) :
    ContMDiffRiemannianMetric (warpedBaseModel m) ∞ (ℝ × GroupCoordinates m)
      (fun a : WarpedBase m => TangentSpace (warpedBaseModel m) a) :=
  (riemannianMetric 0 m).pullback warpedBaseToReduced
    (by simpa using warpedBaseToReduced_contMDiff m) warpedBaseToReduced_injective_mfderiv

theorem warpedBaseMetric_inner {m : ℕ} (a : WarpedBase m)
    (v w : TangentSpace (warpedBaseModel m) a) :
    (warpedBaseMetric m).inner a v w =
      v.1 * w.1 + (paperA (a.1 : ℝ)) ^ 2 *
        ((∑ i, v.2.1 i * w.2.1 i) + ∑ i, v.2.2.1 i * w.2.2.1 i) +
      (paperB (a.1 : ℝ)) ^ 2 * (heisTheta a.2 v.2 * heisTheta a.2 w.2) := by
  rw [warpedBaseMetric, ContMDiffRiemannianMetric.pullback_inner, riemannianMetric_inner]
  change metricTensor (warpedBaseToReduced a)
    (mvfderiv (warpedBaseModel m) warpedBaseToReduced a v)
    (mvfderiv (warpedBaseModel m) warpedBaseToReduced a w) = _
  rw [warpedBaseToReduced_mvfderiv, warpedBaseToReduced_mvfderiv, Reduced.metricTensor_apply]
  rfl

/-- The canonical induced round metric, restricted from analytic to smooth
regularity. Its bilinear form is the standard ambient Euclidean pairing. -/
def roundMetric (p : ℕ) :
    ContMDiffRiemannianMetric (𝓡 p) ∞ (EuclideanSpace ℝ (Fin p))
      (fun u : RoundSphere p => TangentSpace (𝓡 p) u) :=
  { TauCeti.sphereRoundMetric (E := AngularAmbient p) (n := p) with
    contMDiff := (TauCeti.sphereRoundMetric (E := AngularAmbient p)
      (n := p)).contMDiff.of_le le_top }

theorem roundMetric_inner {p : ℕ} (u : RoundSphere p)
    (v w : TangentSpace (𝓡 p) u) :
    (roundMetric p).inner u v w = roundBilinearForm u v w := by
  change (TauCeti.sphereRoundMetric (E := AngularAmbient p) (n := p)).inner u v w = _
  rw [TauCeti.sphereRoundMetric_inner]
  rfl

def sphereWarp {m : ℕ} (a : WarpedBase m) : ℝ := paperF a.1

theorem paperF_contDiff : ContDiff ℝ ∞ paperF := by
  have hu : ContDiff ℝ ∞ paperU := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_id.mul (hu.rpow_const_of_ne fun r => (paperU_pos r).ne')

theorem sphereWarp_contMDiff (m : ℕ) :
    ContMDiff (warpedBaseModel m) 𝓘(ℝ, ℝ) ∞ (@sphereWarp m) :=
  paperF_contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_fst)

theorem sphereWarp_pos {m : ℕ} (a : WarpedBase m) : 0 < sphereWarp a :=
  paperF_pos a.1.property

/-- A genuine smooth warped-product metric, with the exact source functions
and the canonical round sphere as its fibre. -/
def warpedRiemannianMetric (p m : ℕ) :
    ContMDiffRiemannianMetric (warpedPolarModel p m) ∞
      ((ℝ × GroupCoordinates m) × EuclideanSpace ℝ (Fin p))
      (fun a : WarpedPolarDomain p m => TangentSpace (warpedPolarModel p m) a) :=
  (warpedBaseMetric m).warpedProdTangentSpace sphereWarp (sphereWarp_contMDiff m)
    (fun a => (sphereWarp_pos a).ne') (roundMetric p)

theorem warpedRiemannianMetric_inner {p m : ℕ} (a : WarpedPolarDomain p m)
    (v w : TangentSpace (warpedPolarModel p m) a) :
    (warpedRiemannianMetric p m).inner a v w =
      (warpedBaseMetric m).inner a.1 v.1 w.1 +
        (paperF (a.1.1 : ℝ)) ^ 2 * roundBilinearForm a.2 v.2 w.2 := by
  rw [warpedRiemannianMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply, roundMetric_inner, sphereWarp]

@[instance_reducible] def warpedBaseRiemannianBundle (m : ℕ) :
    RiemannianBundle (fun a : WarpedBase m => TangentSpace (warpedBaseModel m) a) :=
  ⟨(warpedBaseMetric m).toRiemannianMetric⟩

@[instance_reducible] def warpedPolarRiemannianBundle (p m : ℕ) :
    RiemannianBundle
      (fun a : WarpedPolarDomain p m => TangentSpace (warpedPolarModel p m) a) :=
  ⟨(warpedRiemannianMetric p m).toRiemannianMetric⟩

attribute [local instance] warpedBaseRiemannianBundle warpedPolarRiemannianBundle

/-- The constructed metric satisfies the library's genuine warped-product
structure, with the canonical round-sphere Riemannian bundle. -/
theorem isWarpedProduct_paper (p m : ℕ) :
    IsWarpedProduct (warpedBaseModel m) (𝓡 p) (RoundSphere p) (@sphereWarp m) := by
  apply isWarpedProduct_of_eq (fun a => (sphereWarp_pos a).ne')
  change (warpedRiemannianMetric p m).toRiemannianMetric =
    (warpedBaseMetric m).toRiemannianMetric.warpedProdTangentSpace sphereWarp
      (fun a => (sphereWarp_pos a).ne')
      (TauCeti.sphereRoundMetric (E := AngularAmbient p) (n := p)).toRiemannianMetric
  rw [warpedRiemannianMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric]
  rfl

theorem polarRadius_mvfderiv {p m : ℕ} (a : PolarDomain p m)
    (v : TangentSpace (polarModel p m) a) :
    mvfderiv (polarModel p m) polarRadius a v = v.1 := by
  change mvfderiv (polarModel p m) (Subtype.val ∘ Prod.fst) a v = _
  rw [mvfderiv_comp_apply a
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) mdifferentiableAt_fst,
    mfderiv_fst]
  exact mvfderiv_subtype_val_apply a.1 v.1

theorem polarAngular_mfderiv {p m : ℕ} (a : PolarDomain p m)
    (v : TangentSpace (polarModel p m) a) :
    mfderiv (polarModel p m) (𝓡 p) polarAngular a v = v.2.1 := by
  change mfderiv (polarModel p m) (𝓡 p) (Prod.fst ∘ Prod.snd) a v = _
  rw [mfderiv_comp a mdifferentiableAt_fst mdifferentiableAt_snd]
  simp only [mfderiv_fst, mfderiv_snd]
  rfl

theorem polarGroup_mvfderiv {p m : ℕ} (a : PolarDomain p m)
    (v : TangentSpace (polarModel p m) a) :
    mvfderiv (polarModel p m) polarGroup a v = v.2.2 := by
  change mvfderiv (polarModel p m) (Prod.snd ∘ Prod.snd) a v = _
  rw [mvfderiv_comp_apply a mdifferentiableAt_snd mdifferentiableAt_snd,
    mfderiv_snd]
  change mvfderiv ((𝓡 p).prod 𝓘(ℝ, GroupCoordinates m)) Prod.snd a.2 v.2 = _
  change mfderiv ((𝓡 p).prod 𝓘(ℝ, GroupCoordinates m)) 𝓘(ℝ, GroupCoordinates m)
    Prod.snd a.2 v.2 = _
  rw [mfderiv_snd]
  rfl

theorem warpedPolarReorder_mfderiv {p m : ℕ} (a : WarpedPolarDomain p m)
    (v : TangentSpace (warpedPolarModel p m) a) :
    mfderiv (warpedPolarModel p m) (polarModel p m) (warpedPolarReorder p m) a v =
      (v.1.1, v.2, v.1.2) := by
  have hr : MDifferentiableAt (warpedPolarModel p m) 𝓘(ℝ, ℝ)
      (fun a : WarpedPolarDomain p m => a.1.1) a :=
    mdifferentiableAt_fst.comp a mdifferentiableAt_fst
  have hh : MDifferentiableAt (warpedPolarModel p m) 𝓘(ℝ, GroupCoordinates m)
      (fun a : WarpedPolarDomain p m => a.1.2) a :=
    mdifferentiableAt_snd.comp a mdifferentiableAt_fst
  change mfderiv (warpedPolarModel p m) (polarModel p m)
    (fun a : WarpedPolarDomain p m => (a.1.1, a.2, a.1.2)) a v = _
  rw [mfderiv_prodMk hr (mdifferentiableAt_snd.prodMk hh),
    mfderiv_prodMk mdifferentiableAt_snd hh]
  have hrf := mfderiv_comp a
    (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, GroupCoordinates m)))
    (mdifferentiableAt_fst (I := warpedBaseModel m) (I' := 𝓡 p))
  have hhf := mfderiv_comp a
    (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, GroupCoordinates m)))
    (mdifferentiableAt_fst (I := warpedBaseModel m) (I' := 𝓡 p))
  change (mfderiv (warpedPolarModel p m) 𝓘(ℝ, ℝ)
      (Prod.fst ∘ Prod.fst) a v,
    mfderiv (warpedPolarModel p m) (𝓡 p) Prod.snd a v,
    mfderiv (warpedPolarModel p m) 𝓘(ℝ, GroupCoordinates m)
      (Prod.snd ∘ Prod.fst) a v) = _
  rw [hrf, hhf]
  simp only [mfderiv_fst, mfderiv_snd]
  rfl

@[simp] theorem warpedPolarReorder_apply {p m : ℕ} (a : WarpedPolarDomain p m) :
    warpedPolarReorder p m a = (a.1.1, a.2, a.1.2) := rfl

def warpedPolarAmbientMap {p m : ℕ} (a : WarpedPolarDomain p m) : Space p m :=
  polarAmbientMap (warpedPolarReorder p m a)

@[simp] theorem warpedPolarAmbientMap_eq_diffeomorph {p m : ℕ}
    (a : WarpedPolarDomain p m) :
    warpedPolarAmbientMap a = (warpedPolarDiffeomorph p m a).val := rfl

theorem warpedPolarAmbientMap_nonaxis {p m : ℕ} (a : WarpedPolarDomain p m) :
    (warpedPolarAmbientMap a).1 ≠ 0 :=
  (warpedPolarDiffeomorph p m a).property

theorem warpedPolarAmbientMap_covers_nonaxis {p m : ℕ} (q : nonaxis p m) :
    ∃ a : WarpedPolarDomain p m, warpedPolarAmbientMap a = q.val := by
  refine ⟨(warpedPolarDiffeomorph p m).symm q, ?_⟩
  rw [warpedPolarAmbientMap_eq_diffeomorph, Diffeomorph.apply_symm_apply]

theorem warpedPolarAmbientMap_contMDiff (p m : ℕ) :
    ContMDiff (warpedPolarModel p m) 𝓘(ℝ, Space p m) ∞ (@warpedPolarAmbientMap p m) :=
  (polarAmbientMap_contMDiff p m).comp (warpedPolarReorder p m).contMDiff

/-- The exact paper metric is the genuine warped metric in the actual polar
coordinates, evaluated on the actual manifold differential. -/
theorem warpedPolarAmbientMap_metric_pairing {p m : ℕ} (a : WarpedPolarDomain p m)
    (v w : TangentSpace (warpedPolarModel p m) a) :
    metricTensor (warpedPolarAmbientMap a)
      (mvfderiv (warpedPolarModel p m) warpedPolarAmbientMap a v)
      (mvfderiv (warpedPolarModel p m) warpedPolarAmbientMap a w) =
      (warpedRiemannianMetric p m).inner a v w := by
  have hp := (polarAmbientMap_contMDiff p m).mdifferentiableAt
    (x := warpedPolarReorder p m a) (by simp)
  have he := (warpedPolarReorder p m).contMDiff.mdifferentiableAt (x := a) (by simp)
  change metricTensor (polarAmbientMap (warpedPolarReorder p m a))
    (mvfderiv (warpedPolarModel p m) (polarAmbientMap ∘ warpedPolarReorder p m) a v)
    (mvfderiv (warpedPolarModel p m) (polarAmbientMap ∘ warpedPolarReorder p m) a w) = _
  rw [mvfderiv_comp_apply a hp he, mvfderiv_comp_apply a hp he,
    warpedPolarReorder_mfderiv a v, warpedPolarReorder_mfderiv a w,
    polarAmbientMap_metric_pairing,
    warpedRiemannianMetric_inner a v w, warpedBaseMetric_inner a.1 v.1 w.1]
  simp only [polarRadius_mvfderiv, polarGroup_mvfderiv, polarAngular_mfderiv,
    warpedPolarReorder_apply, polarRadius, heisTheta]
  ring

theorem warpedPolarAmbientMap_injective_mvfderiv {p m : ℕ} (a : WarpedPolarDomain p m) :
    Function.Injective (mvfderiv (warpedPolarModel p m) warpedPolarAmbientMap a) := by
  intro v w hvw
  by_contra hne
  have hv : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hd : mvfderiv (warpedPolarModel p m) warpedPolarAmbientMap a (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hpos := (warpedRiemannianMetric p m).pos a (v - w) hv
  have hpair := warpedPolarAmbientMap_metric_pairing a (v - w) (v - w)
  rw [hd, map_zero] at hpair
  exact (ne_of_gt hpos) hpair.symm

theorem warpedPolarAmbientMap_injective_mfderiv {p m : ℕ} (a : WarpedPolarDomain p m) :
    Function.Injective
      (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a) :=
  TauCeti.injective_mvfderiv_iff.mp (warpedPolarAmbientMap_injective_mvfderiv a)

/-- The actual polar differential is a continuous linear equivalence. Equal
dimension and injectivity are proved for the genuine tangent spaces. -/
theorem warpedPolarAmbientMap_isInvertible {p m : ℕ} (a : WarpedPolarDomain p m) :
    (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a).IsInvertible := by
  let L := mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a
  have hinj : Function.Injective L := warpedPolarAmbientMap_injective_mfderiv a
  have hdim : Module.finrank ℝ (TangentSpace (warpedPolarModel p m) a) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Space p m) (warpedPolarAmbientMap a)) := by
    change Module.finrank ℝ ((ℝ × GroupCoordinates m) × EuclideanSpace ℝ (Fin p)) =
      Module.finrank ℝ (Space p m)
    simp [Space, GroupCoordinates]
    omega
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- Independently formed actual pullback of the Cartesian metric through the
genuine polar map. The next equality identifies it with the warped metric. -/
def warpedPolarPullbackMetric (p m : ℕ) :
    ContMDiffRiemannianMetric (warpedPolarModel p m) ∞
      ((ℝ × GroupCoordinates m) × EuclideanSpace ℝ (Fin p))
      (fun a : WarpedPolarDomain p m => TangentSpace (warpedPolarModel p m) a) :=
  (riemannianMetric p m).pullback warpedPolarAmbientMap
    (by simpa using warpedPolarAmbientMap_contMDiff p m) warpedPolarAmbientMap_injective_mfderiv

theorem warpedPolarPullbackMetric_inner {p m : ℕ} (a : WarpedPolarDomain p m)
    (v w : TangentSpace (warpedPolarModel p m) a) :
    (warpedPolarPullbackMetric p m).inner a v w =
      (warpedRiemannianMetric p m).inner a v w := by
  rw [warpedPolarPullbackMetric, ContMDiffRiemannianMetric.pullback_inner, riemannianMetric_inner]
  exact warpedPolarAmbientMap_metric_pairing a v w

theorem warpedPolarPullbackMetric_eq (p m : ℕ) :
    warpedPolarPullbackMetric p m = warpedRiemannianMetric p m := by
  apply ContMDiffRiemannianMetric.ext
  exact warpedPolarPullbackMetric_inner

/-- Positive radial coordinates are an actual local Riemannian isometry to
the previously constructed global radial-Heisenberg base. The target bundle
is stated explicitly to identify the exact metric being transported. -/
theorem warpedBaseToReduced_isLocalRiemannianIsometry (m : ℕ) :
    letI : RiemannianBundle
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ, Reduced.Space m) q) :=
      ⟨(riemannianMetric 0 m).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (warpedBaseModel m) 𝓘(ℝ, Reduced.Space m)
      (@warpedBaseToReduced m) := by
  letI : RiemannianBundle
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ, Reduced.Space m) q) :=
    ⟨(riemannianMetric 0 m).toRiemannianMetric⟩
  exact (riemannianMetric 0 m).isLocalRiemannianIsometry_pullback_of_isInvertible
    (by simpa using warpedBaseToReduced_contMDiff m) warpedBaseToReduced_isInvertible

/-- The genuine polar map is an actual local Riemannian isometry from the
warped metric to the Cartesian metric. This supplies geometric curvature
transport, rather than a replacement definition of curvature. -/
theorem warpedPolarAmbientMap_isLocalRiemannianIsometry (p m : ℕ) :
    letI : RiemannianBundle
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
      ⟨(riemannianMetric p m).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (warpedPolarModel p m) 𝓘(ℝ, Space p m)
      (@warpedPolarAmbientMap p m) := by
  letI : RiemannianBundle
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
    ⟨(riemannianMetric p m).toRiemannianMetric⟩
  refine
    { contMDiff := warpedPolarAmbientMap_contMDiff p m
      isInvertible_mfderiv := warpedPolarAmbientMap_isInvertible
      inner_mfderiv := ?_ }
  intro a v w
  change (riemannianMetric p m).inner (warpedPolarAmbientMap a)
    (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a v)
    (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a w) =
      (warpedRiemannianMetric p m).inner a v w
  rw [riemannianMetric_inner]
  exact warpedPolarAmbientMap_metric_pairing a v w

#print axioms warpedBaseToReduced_injective_mfderiv
#print axioms warpedBaseToReduced_isInvertible
#print axioms warpedBaseMetric
#print axioms warpedBaseMetric_inner
#print axioms warpedRiemannianMetric
#print axioms isWarpedProduct_paper
#print axioms warpedPolarAmbientMap_metric_pairing
#print axioms warpedPolarPullbackMetric_eq
#print axioms warpedPolarAmbientMap_isInvertible
#print axioms warpedBaseToReduced_isLocalRiemannianIsometry
#print axioms warpedPolarAmbientMap_isLocalRiemannianIsometry

end
end RicciVerification.Cartesian
