module

public import RicciVerification.ComparisonWarpedCurvature
public import RicciVerification.CompactRicciExtension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual global Ricci lower bound of the comparison k_S, including both
poles, from its exact warped-sphere first factor and the unit round second
factor. No Ricci or isometry conclusion is a hypothesis. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators Bundle ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

theorem poleMetric_ricciTensor_poleMap {S : ℝ} {p : ℕ} (hS : 0 < S)
    (a : PolePolar S p) (u v : TangentSpace (polePolarModel p) a) :
    (poleMetric p S hS).ricciTensor (poleMap a)
      (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a u)
      (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a v) =
      (poleWarpMetric p S hS).ricciTensor a u v := by
  have h : ((poleMetric p S hS).pullback poleMap (by simpa using poleMap_contMDiff S p)
      (poleMap_injective_mfderiv hS)).ricciTensor a u v =
      (poleMetric p S hS).ricciTensor (poleMap a)
        (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a u)
        (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a v) := by
    rw [ContMDiffRiemannianMetric.ricciTensor_def, ContMDiffRiemannianMetric.ricciTensor_def]
    exact (poleMetric p S hS).ricciTensor_pullback_of_isInvertible
      (by simpa using poleMap_contMDiff S p) (poleMap_isInvertible hS) a u v
  rw [poleMetric_pullback_eq] at h
  exact h.symm

theorem poleWarpMetric_ricci_lower {S : ℝ} {p : ℕ} (hS : 0 < S) (hp : 1 ≤ p)
    (a : PolePolar S p) (u : TangentSpace (polePolarModel p) a) :
    (1/(2*S^2))*(poleWarpMetric p S hS).inner a u u ≤
      (poleWarpMetric p S hS).ricciTensor a u u := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr := profile_radial_lower hS a.1.property
  have hs := profile_spherical_lower hS a.1.property hpR
  have hd : 0 ≤ -(deriv (deriv (profile S)) a.1 / profile S a.1) :=
    le_trans (by positivity) hr
  have hrp : 1/(2*S^2) ≤ -(p : ℝ)*deriv (deriv (profile S)) a.1 / profile S a.1 := by
    calc
      _ ≤ -(deriv (deriv (profile S)) a.1 / profile S a.1) := hr
      _ ≤ (p : ℝ) * (-(deriv (deriv (profile S)) a.1 / profile S a.1)) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hpR) hd]
      _ = _ := by ring
  have hsprod := mul_le_mul_of_nonneg_right hs (sq_nonneg (profile S a.1))
  have he : (((p : ℝ)-1)*(1-(deriv (profile S) a.1)^2)/(profile S a.1)^2 -
      deriv (deriv (profile S)) a.1/profile S a.1) * (profile S a.1)^2 =
      ((p : ℝ)-1)*(1-(deriv (profile S) a.1)^2) -
        profile S a.1*deriv (deriv (profile S)) a.1 := by
    field_simp [(profile_pos hS a.1.property).ne']
    <;> ring
  rw [he] at hsprod
  have h1 := mul_le_mul_of_nonneg_right hrp (mul_self_nonneg u.1)
  have hround : 0 ≤ Cartesian.roundBilinearForm a.2 u.2 u.2 := by
    simp only [Cartesian.roundBilinearForm, Cartesian.sphereInclusionTangent,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact real_inner_self_nonneg
  have h2 := mul_le_mul_of_nonneg_right hsprod hround
  rw [poleWarpMetric_inner, poleWarpMetric_ricciTensor]
  nlinarith only [h1,h2]

theorem roundMetric_ricciTensor {m : ℕ} (z : Compact.HopfSphere m)
    (u v : TangentSpace (𝓡 (2*m+1)) z) :
    (roundMetric m).ricciTensor z u v = (2*(m : ℝ))*(roundMetric m).inner z u v := by
  letI : RiemannianBundle (fun z : Compact.HopfSphere m => TangentSpace (𝓡 (2*m+1)) z) :=
    ⟨(roundMetric m).toRiemannianMetric⟩
  have h := congrArg (fun T => T u v) (TauCeti.ricciTensor_sphereRoundMetric_ofLE z)
  rw [(roundMetric m).ricciTensor_def]
  have hh : (leviCivitaConnection (𝓡 (2*m+1)) (Compact.HopfSphere m)).ricciTensor z u v =
      (((2*m+1 : ℕ) : ℝ)-1)*inner ℝ u v := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply] using h
  rw [hh, (roundMetric m).inner_eq]
  push_cast
  ring

theorem riemannianMetric_ricciTensor {S : ℝ} {p m : ℕ} (hS : 0 < S)
    (q : Manifold p m) (u v : TangentSpace (model p m) q) :
    (riemannianMetric p m S hS).ricciTensor q u v =
      (poleMetric p S hS).ricciTensor q.1 u.1 v.1 + (roundMetric m).ricciTensor q.2 u.2 v.2 := by
  simpa only [riemannianMetric, ContMDiffRiemannianMetric.ricciTensor_def,
    tangentSpaceProdEquiv_apply] using
    (poleMetric p S hS).ricciTensor_prodTangentSpace (roundMetric m) q u v

/-- The actual global comparison metric satisfies the source Ricci margin.
The stronger domains S≥1, p≥1, m≥1 include the paper's p≥9 and m∈{1,2}. -/
theorem riemannianMetric_ricci_lower {S : ℝ} {p m : ℕ} (hS : 1 ≤ S)
    (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      (1/(2*S^2))*(riemannianMetric p m S (by linarith)).inner q u u ≤
        (riemannianMetric p m S (by linarith)).ricciTensor q u u := by
  have hs : 0 < S := by linarith
  apply Compact.ricci_lower_extension (riemannianMetric p m S hs) (1/(2*S^2))
  intro q hq u
  obtain ⟨a, ha, rfl⟩ := Compact.meridianSphereMap_covers_awayFromPoles hs q hq
  let b : PolePolar S p := (⟨a.1.1,ha⟩,a.2)
  have h1 : (1/(2*S^2))*(poleMetric p S hs).inner (poleMap b) u.1 u.1 ≤
      (poleMetric p S hs).ricciTensor (poleMap b) u.1 u.1 := by
    obtain ⟨v,hv⟩ := (poleMap_isInvertible hs b).surjective u.1
    rw [← hv, poleMetric_polar_pairing hs, poleMetric_ricciTensor_poleMap hs]
    rw [← poleWarpMetric_inner hs]
    exact poleWarpMetric_ricci_lower hs hp b v
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs2 : (1 : ℝ) ≤ S^2 := by nlinarith
  have hcoeff : 1/(2*S^2) ≤ 2*(m : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*S^2)).mpr
    nlinarith
  have hround : 0 ≤ (roundMetric m).inner a.1.2 u.2 u.2 := by
    by_cases hz : u.2 = 0
    · simp [hz]
    · exact ((roundMetric m).pos a.1.2 u.2 hz).le
  have h2 := mul_le_mul_of_nonneg_right hcoeff hround
  rw [riemannianMetric_ricciTensor hs, roundMetric_ricciTensor]
  rw [riemannianMetric, ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply]
  change (1/(2*S^2)) * ((poleMetric p S hs).inner (poleMap b) u.1 u.1 +
      (roundMetric m).inner a.1.2 u.2 u.2) ≤
    (poleMetric p S hs).ricciTensor (poleMap b) u.1 u.1 +
      2*(m : ℝ)*(roundMetric m).inner a.1.2 u.2 u.2
  nlinarith only [h1,h2]

end
end RicciVerification.Comparison
