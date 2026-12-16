module

public import RicciVerification.CompactCharts
public import RicciVerification.WarpedMetric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import Mathlib.Tactic.Ring

/-!
# Genuine warped-product identification on the compact meridian interval

The base metric is an actual pullback of the constructed compact metric
with `p=0`. The fibre is the canonical round `S^p`, and its warp is exactly
`f(S sin(s/S))`. The source interval excludes both collapsing poles.
-/

@[expose] public section

open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section

attribute [local instance] poleDimension hopfDimension angularDimension

def meridianInterval (S : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo 0 (Real.pi * S), isOpen_Ioo⟩

abbrev OpenBase (S : ℝ) (m : ℕ) := meridianInterval S × HopfSphere m
abbrev openBaseModel (m : ℕ) := meridianBaseModel m
abbrev OpenPolar (S : ℝ) (p m : ℕ) := OpenBase S m × Cartesian.RoundSphere p
abbrev openPolarModel (p m : ℕ) := meridianModel p m

def baseInclusion {S : ℝ} {m : ℕ} (a : OpenBase S m) : MeridianBase m :=
  (a.1, a.2)

theorem baseInclusion_contMDiff (S : ℝ) (m : ℕ) :
    ContMDiff (openBaseModel m) (meridianBaseModel m) ∞ (@baseInclusion S m) :=
  (contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd

theorem baseInclusion_mfderiv {S : ℝ} {m : ℕ} (a : OpenBase S m)
    (v : TangentSpace (openBaseModel m) a) :
    mfderiv (openBaseModel m) (meridianBaseModel m) baseInclusion a v = v := by
  have hr : MDifferentiableAt (openBaseModel m) 𝓘(ℝ, ℝ)
      (fun a : OpenBase S m => (a.1 : ℝ)) a :=
    (contMDiff_subtypeVal.comp contMDiff_fst (n := 1)).mdifferentiableAt one_ne_zero
  have hp := hr.mfderiv_prodMk_apply (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ))
    (I' := 𝓡 (2 * m + 1))) v
  have hrad : mfderiv (openBaseModel m) 𝓘(ℝ, ℝ)
      (fun a : OpenBase S m => (a.1 : ℝ)) a v = v.1 := by
    change mvfderiv (openBaseModel m) (Subtype.val ∘ Prod.fst) a v = _
    rw [TauCeti.mvfderiv_comp_fst_apply]
    exact mvfderiv_subtype_val_apply a.1 v.1
  change mfderiv (openBaseModel m) (meridianBaseModel m)
    (fun a : OpenBase S m => ((a.1 : ℝ), a.2)) a v = _
  rw [hp, hrad, mfderiv_snd]
  rfl

def polarInclusion {S : ℝ} {p m : ℕ} (a : OpenPolar S p m) : MeridianDomain p m :=
  (baseInclusion a.1, a.2)

theorem polarInclusion_contMDiff (S : ℝ) (p m : ℕ) :
    ContMDiff (openPolarModel p m) (meridianModel p m) ∞ (@polarInclusion S p m) :=
  ((baseInclusion_contMDiff S m).comp contMDiff_fst).prodMk contMDiff_snd

theorem polarInclusion_mfderiv {S : ℝ} {p m : ℕ} (a : OpenPolar S p m)
    (v : TangentSpace (openPolarModel p m) a) :
    mfderiv (openPolarModel p m) (meridianModel p m) polarInclusion a v = v := by
  have hfst : MDifferentiableAt (openPolarModel p m) (openBaseModel m)
      (Prod.fst : OpenPolar S p m → OpenBase S m) a := mdifferentiableAt_fst
  have hb : MDifferentiableAt (openPolarModel p m) (meridianBaseModel m)
      (baseInclusion ∘ Prod.fst) a :=
    ((baseInclusion_contMDiff S m).mdifferentiableAt (x := a.1) (by simp)).comp a hfst
  have hp := hb.mfderiv_prodMk_apply (mdifferentiableAt_snd
    (I := openBaseModel m) (I' := 𝓡 p)) v
  have hbase : mfderiv (openPolarModel p m) (meridianBaseModel m)
      (baseInclusion ∘ Prod.fst) a v = v.1 := by
    have hc := mfderiv_comp_apply a
      ((baseInclusion_contMDiff S m).mdifferentiableAt (x := a.1) (by simp)) hfst v
    rw [mfderiv_fst] at hc
    calc
      _ = mfderiv (openBaseModel m) (meridianBaseModel m) baseInclusion a.1 v.1 := by
        convert! hc using 1
      _ = _ := baseInclusion_mfderiv a.1 v.1
  calc
    _ = (mfderiv (openPolarModel p m) (meridianBaseModel m)
        (baseInclusion ∘ Prod.fst) a v,
        mfderiv (openPolarModel p m) (𝓡 p) Prod.snd a v) := by
      convert! hp using 1
    _ = v := by rw [hbase, mfderiv_snd]; rfl

/-- A fixed point of the genuine zero-dimensional angular sphere. -/
def zeroAngular : Cartesian.RoundSphere 0 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)), by
    change (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : Cartesian.AngularAmbient 0) ∈
      Metric.sphere (0 : Cartesian.AngularAmbient 0) 1
    rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)]
    simp⟩

def baseMeridian {S : ℝ} {m : ℕ} (a : OpenBase S m) : MeridianDomain 0 m :=
  (baseInclusion a, zeroAngular)

theorem baseMeridian_contMDiff (S : ℝ) (m : ℕ) :
    ContMDiff (openBaseModel m) (meridianModel 0 m) ∞ (@baseMeridian S m) :=
  (baseInclusion_contMDiff S m).prodMk contMDiff_const

theorem baseMeridian_mfderiv {S : ℝ} {m : ℕ} (a : OpenBase S m)
    (v : TangentSpace (openBaseModel m) a) :
    mfderiv (openBaseModel m) (meridianModel 0 m) baseMeridian a v = (v, 0) := by
  have hp := ((baseInclusion_contMDiff S m).mdifferentiableAt (x := a) (by simp)).mfderiv_prodMk_apply
    (mdifferentiableAt_const (I := openBaseModel m) (I' := 𝓡 0) (c := zeroAngular)) v
  change mfderiv (openBaseModel m) (meridianModel 0 m)
    (fun a : OpenBase S m => (baseInclusion a, zeroAngular)) a v = _
  rw [hp, baseInclusion_mfderiv, mfderiv_const]
  rfl

def baseToCompact {S : ℝ} {m : ℕ} (a : OpenBase S m) : Manifold 0 m :=
  meridianSphereMap S (baseMeridian a)

theorem baseToCompact_contMDiff (S : ℝ) (m : ℕ) :
    ContMDiff (openBaseModel m) (model 0 m) ∞ (@baseToCompact S m) :=
  (meridianSphereMap_contMDiff 0 m S).comp (baseMeridian_contMDiff S m)

theorem baseToCompact_mfderiv {S : ℝ} {m : ℕ} (a : OpenBase S m)
    (v : TangentSpace (openBaseModel m) a) :
    mfderiv (openBaseModel m) (model 0 m) baseToCompact a v =
      mfderiv (meridianModel 0 m) (model 0 m) (meridianSphereMap S)
        (baseMeridian a) (v, 0) := by
  have hf := (meridianSphereMap_contMDiff 0 m S).mdifferentiableAt
    (x := baseMeridian a) (by simp)
  have hg := (baseMeridian_contMDiff S m).mdifferentiableAt (x := a) (by simp)
  rw [show @baseToCompact S m = meridianSphereMap S ∘ baseMeridian from rfl,
    mfderiv_comp_apply a hf hg, baseMeridian_mfderiv]

theorem baseToCompact_injective_mfderiv {S : ℝ} {m : ℕ} (hS : 0 < S) (a : OpenBase S m) :
    Function.Injective (mfderiv (openBaseModel m) (model 0 m) baseToCompact a) := by
  intro v w h
  rw [baseToCompact_mfderiv, baseToCompact_mfderiv] at h
  have hm := meridianSphereMap_injective_mfderiv hS.ne' (baseMeridian a)
    (meridian_sin_pos hS a.1.property).ne' h
  exact congrArg Prod.fst hm

/-- The actual smooth positive base metric for the compact single warp. -/
def baseMetric (S : ℝ) (m : ℕ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (openBaseModel m) ∞
      (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun a : OpenBase S m => TangentSpace (openBaseModel m) a) :=
  (riemannianMetric 0 m S hS).pullback baseToCompact
    (by simpa using baseToCompact_contMDiff S m) (baseToCompact_injective_mfderiv hS)

theorem baseMetric_inner {S : ℝ} {m : ℕ} (hS : 0 < S) (a : OpenBase S m)
    (v w : TangentSpace (openBaseModel m) a) :
    (baseMetric S m hS).inner a v w =
      v.1 * w.1 + (paperA (meridianRadius S a.1) ^ 2 / κ S) *
        hopfHorizontalForm a.2 v.2 w.2 +
      ((paperB (meridianRadius S a.1) + κ S) ^ 2 / (4 * κ S ^ 2)) *
        (hopfOneForm a.2 v.2 * hopfOneForm a.2 w.2) := by
  rw [baseMetric, ContMDiffRiemannianMetric.pullback_inner,
    baseToCompact_mfderiv, baseToCompact_mfderiv]
  have hround : Cartesian.roundBilinearForm zeroAngular 0 0 = 0 := by
    rw [map_zero]
  simpa [baseToCompact, baseMeridian, baseInclusion, hround] using
    riemannianMetric_meridian_pullback hS (baseMeridian a) (v, 0) (w, 0)

def sphereWarp {S : ℝ} {m : ℕ} (a : OpenBase S m) : ℝ :=
  paperF (meridianRadius S a.1)

theorem sphereWarp_contMDiff (S : ℝ) (m : ℕ) :
    ContMDiff (openBaseModel m) 𝓘(ℝ, ℝ) ∞ (@sphereWarp S m) := by
  have hr : ContMDiff (openBaseModel m) 𝓘(ℝ, ℝ) ∞
      (fun a : OpenBase S m => (a.1 : ℝ)) := contMDiff_subtypeVal.comp contMDiff_fst
  have hs : ContDiff ℝ ∞ (meridianRadius S) := by
    unfold meridianRadius θ
    fun_prop
  exact Cartesian.paperF_contDiff.contMDiff.comp (hs.contMDiff.comp hr)

theorem sphereWarp_pos {S : ℝ} {m : ℕ} (hS : 0 < S) (a : OpenBase S m) :
    0 < sphereWarp a :=
  paperF_pos (mul_pos hS (meridian_sin_pos hS a.1.property))

def warpedMetric (S : ℝ) (p m : ℕ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (openPolarModel p m) ∞
      ((ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) × EuclideanSpace ℝ (Fin p))
      (fun a : OpenPolar S p m => TangentSpace (openPolarModel p m) a) :=
  (baseMetric S m hS).warpedProdTangentSpace sphereWarp (sphereWarp_contMDiff S m)
    (fun a => (sphereWarp_pos hS a).ne') (Cartesian.roundMetric p)

theorem warpedMetric_inner {S : ℝ} {p m : ℕ} (hS : 0 < S) (a : OpenPolar S p m)
    (v w : TangentSpace (openPolarModel p m) a) :
    (warpedMetric S p m hS).inner a v w =
      (baseMetric S m hS).inner a.1 v.1 w.1 +
        paperF (meridianRadius S a.1.1) ^ 2 * Cartesian.roundBilinearForm a.2 v.2 w.2 := by
  rw [warpedMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply, Cartesian.roundMetric_inner, sphereWarp]

@[instance_reducible] def baseRiemannianBundle (S : ℝ) (m : ℕ) (hS : 0 < S) :
    RiemannianBundle (fun a : OpenBase S m => TangentSpace (openBaseModel m) a) :=
  ⟨(baseMetric S m hS).toRiemannianMetric⟩

@[instance_reducible] def polarRiemannianBundle (S : ℝ) (p m : ℕ) (hS : 0 < S) :
    RiemannianBundle (fun a : OpenPolar S p m => TangentSpace (openPolarModel p m) a) :=
  ⟨(warpedMetric S p m hS).toRiemannianMetric⟩

theorem isWarpedProduct_compact (S : ℝ) (p m : ℕ) (hS : 0 < S) :
    letI := baseRiemannianBundle S m hS
    letI := polarRiemannianBundle S p m hS
    IsWarpedProduct (openBaseModel m) (𝓡 p) (Cartesian.RoundSphere p) (@sphereWarp S m) := by
  letI := baseRiemannianBundle S m hS
  letI := polarRiemannianBundle S p m hS
  apply isWarpedProduct_of_eq (fun a => (sphereWarp_pos hS a).ne')
  change (warpedMetric S p m hS).toRiemannianMetric =
    (baseMetric S m hS).toRiemannianMetric.warpedProdTangentSpace sphereWarp
      (fun a => (sphereWarp_pos hS a).ne')
      (TauCeti.sphereRoundMetric (E := Cartesian.AngularAmbient p) (n := p)).toRiemannianMetric
  rw [warpedMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric]
  rfl

def polarMap {S : ℝ} {p m : ℕ} (a : OpenPolar S p m) : Manifold p m :=
  meridianSphereMap S (polarInclusion a)

theorem polarMap_contMDiff (S : ℝ) (p m : ℕ) :
    ContMDiff (openPolarModel p m) (model p m) ∞ (@polarMap S p m) :=
  (meridianSphereMap_contMDiff p m S).comp (polarInclusion_contMDiff S p m)

theorem polarMap_mfderiv {S : ℝ} {p m : ℕ} (a : OpenPolar S p m)
    (v : TangentSpace (openPolarModel p m) a) :
    mfderiv (openPolarModel p m) (model p m) polarMap a v =
      mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) (polarInclusion a) v := by
  have hf := (meridianSphereMap_contMDiff p m S).mdifferentiableAt
    (x := polarInclusion a) (by simp)
  have hg := (polarInclusion_contMDiff S p m).mdifferentiableAt (x := a) (by simp)
  rw [show @polarMap S p m = meridianSphereMap S ∘ polarInclusion from rfl,
    mfderiv_comp_apply a hf hg, polarInclusion_mfderiv]

theorem polarMap_injective_mfderiv {S : ℝ} {p m : ℕ} (hS : 0 < S) (a : OpenPolar S p m) :
    Function.Injective (mfderiv (openPolarModel p m) (model p m) polarMap a) := by
  intro v w h
  rw [polarMap_mfderiv, polarMap_mfderiv] at h
  exact meridianSphereMap_injective_mfderiv hS.ne' (polarInclusion a)
    (meridian_sin_pos hS a.1.1.property).ne' h

theorem polarMap_isInvertible {S : ℝ} {p m : ℕ} (hS : 0 < S) (a : OpenPolar S p m) :
    (mfderiv (openPolarModel p m) (model p m) polarMap a).IsInvertible := by
  let L := mfderiv (openPolarModel p m) (model p m) polarMap a
  have hinj : Function.Injective L := polarMap_injective_mfderiv hS a
  have hdim : Module.finrank ℝ (TangentSpace (openPolarModel p m) a) =
      Module.finrank ℝ (TangentSpace (model p m) (polarMap a)) := by
    change Module.finrank ℝ ((ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) ×
        EuclideanSpace ℝ (Fin p)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1)))
    simp
    omega
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

theorem polarMap_covers_awayFromPoles {S : ℝ} {p m : ℕ} (hS : 0 < S)
    (q : Manifold p m) (hq : AwayFromPoles q) :
    ∃ a : OpenPolar S p m, polarMap a = q := by
  obtain ⟨a, ha, heq⟩ := meridianSphereMap_covers_awayFromPoles hS q hq
  exact ⟨((⟨a.1.1, ha⟩, a.1.2), a.2), heq⟩

theorem polarMap_metric_pairing {S : ℝ} {p m : ℕ} (hS : 0 < S) (a : OpenPolar S p m)
    (v w : TangentSpace (openPolarModel p m) a) :
    (riemannianMetric p m S hS).inner (polarMap a)
      (mfderiv (openPolarModel p m) (model p m) polarMap a v)
      (mfderiv (openPolarModel p m) (model p m) polarMap a w) =
      (warpedMetric S p m hS).inner a v w := by
  rw [polarMap_mfderiv, polarMap_mfderiv, warpedMetric_inner, baseMetric_inner]
  have hp := riemannianMetric_meridian_pullback hS (polarInclusion a) v w
  dsimp only [polarInclusion, baseInclusion] at hp
  dsimp only [polarMap, polarInclusion, baseInclusion]
  rw [hp]
  ring

def polarPullbackMetric (S : ℝ) (p m : ℕ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (openPolarModel p m) ∞
      ((ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) × EuclideanSpace ℝ (Fin p))
      (fun a : OpenPolar S p m => TangentSpace (openPolarModel p m) a) :=
  (riemannianMetric p m S hS).pullback polarMap
    (by simpa using polarMap_contMDiff S p m) (polarMap_injective_mfderiv hS)

theorem polarPullbackMetric_eq (S : ℝ) (p m : ℕ) (hS : 0 < S) :
    polarPullbackMetric S p m hS = warpedMetric S p m hS := by
  apply ContMDiffRiemannianMetric.ext
  intro a v w
  rw [polarPullbackMetric, ContMDiffRiemannianMetric.pullback_inner]
  exact polarMap_metric_pairing hS a v w

theorem ricciTensor_warped_to_compact {S : ℝ} {p m : ℕ} (hS : 0 < S)
    (a : OpenPolar S p m) (v w : TangentSpace (openPolarModel p m) a) :
    (riemannianMetric p m S hS).ricciTensor (polarMap a)
      (mfderiv (openPolarModel p m) (model p m) polarMap a v)
      (mfderiv (openPolarModel p m) (model p m) polarMap a w) =
      (warpedMetric S p m hS).ricciTensor a v w := by
  have hp : (polarPullbackMetric S p m hS).ricciTensor a v w =
      (riemannianMetric p m S hS).ricciTensor (polarMap a)
        (mfderiv (openPolarModel p m) (model p m) polarMap a v)
        (mfderiv (openPolarModel p m) (model p m) polarMap a w) := by
    rw [(polarPullbackMetric S p m hS).ricciTensor_def a,
      (riemannianMetric p m S hS).ricciTensor_def (polarMap a)]
    exact (riemannianMetric p m S hS).ricciTensor_pullback_of_isInvertible
      (by simpa using polarMap_contMDiff S p m) (polarMap_isInvertible hS) a v w
  rw [polarPullbackMetric_eq] at hp
  exact hp.symm

#print axioms baseInclusion_mfderiv
#print axioms polarInclusion_mfderiv
#print axioms baseToCompact_injective_mfderiv
#print axioms baseMetric
#print axioms baseMetric_inner
#print axioms isWarpedProduct_compact
#print axioms polarMap_isInvertible
#print axioms polarMap_covers_awayFromPoles
#print axioms polarPullbackMetric_eq
#print axioms ricciTensor_warped_to_compact

end
end RicciVerification.Compact
