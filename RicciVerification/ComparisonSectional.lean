module

public import RicciVerification.ComparisonPolarMetric
public import RicciVerification.MetricCurvatureTransport
public import RicciVerification.CompactSectionalExtension
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.WarpedProd

/-! Genuine nonnegative sectional curvature of the exact global comparison
metric k_S. The polar formula is canonical warped curvature, transported
by the proved actual metric differential, then extended through both poles
using the continuous curvature numerator and globally spanning native fields. -/
@[expose] public section
open Bundle Manifold CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

theorem poleMap_isLocalRiemannianIsometry {S : ℝ} {p : ℕ} (hS : 0 < S) :
    letI : RiemannianBundle (fun a : PolePolar S p => TangentSpace (polePolarModel p) a) :=
      ⟨(poleWarpMetric p S hS).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : PoleSphere p => TangentSpace (𝓡 (p+1)) q) :=
      ⟨(poleMetric p S hS).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (polePolarModel p) (𝓡 (p+1)) (@poleMap S p) := by
  letI : RiemannianBundle (fun a : PolePolar S p => TangentSpace (polePolarModel p) a) :=
    ⟨(poleWarpMetric p S hS).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : PoleSphere p => TangentSpace (𝓡 (p+1)) q) :=
    ⟨(poleMetric p S hS).toRiemannianMetric⟩
  refine { contMDiff := poleMap_contMDiff S p
           isInvertible_mfderiv := poleMap_isInvertible hS
           inner_mfderiv := ?_ }
  intro a u v
  change (poleMetric p S hS).inner (poleMap a)
    (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a u)
    (mfderiv (polePolarModel p) (𝓡 (p+1)) poleMap a v) =
      (poleWarpMetric p S hS).inner a u v
  rw [poleMetric_polar_pairing hS, poleWarpMetric_inner hS]

theorem poleWarpMetric_sectional_nonneg {S : ℝ} {p : ℕ} (hS : 0 < S)
    (a : PolePolar S p) (u v : TangentSpace (polePolarModel p) a) :
    0 ≤ Geometry.metricSectionalCurvature (poleWarpMetric p S hS) a u v := by
  have hRound : Cartesian.roundMetric p =
      (TauCeti.sphereRoundMetric (E := Cartesian.AngularAmbient p) (n := p)).ofLE (m := ∞) le_top := by
    apply ContMDiffRiemannianMetric.ext
    intro x v w
    rw [Cartesian.roundMetric_inner, ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.sphereRoundMetric_inner]
    rfl
  unfold poleWarpMetric
  rw [hRound]
  simpa only [Geometry.metricSectionalCurvature] using
    TauCeti.sectionalCurvature_warpedProdTangentSpace_real_sphere_nonneg
      (Compact.meridianInterval S)
      ((profile_contDiff S).contMDiff.comp contMDiff_subtypeVal)
      (fun r => (profile_pos hS r.property).ne') a
      (profile_second_product_nonpos hS a.1.property)
      (profile_deriv_square_le_one hS.ne' a.1) u v

theorem poleWarpMetric_curvatureNumerator_nonneg {S : ℝ} {p : ℕ} (hS : 0 < S)
    (a : PolePolar S p) (u v : TangentSpace (polePolarModel p) a) :
    0 ≤ Geometry.metricCurvatureNumerator (poleWarpMetric p S hS) a u v :=
  Geometry.metricNumerator_nonneg_of_sectional (poleWarpMetric p S hS)
    (poleWarpMetric_sectional_nonneg hS a) u v

open scoped Bundle in
theorem roundMetric_curvatureNumerator_nonneg {m : ℕ} (q : Compact.HopfSphere m)
    (u v : TangentSpace (𝓡 (2*m+1)) q) :
    0 ≤ Geometry.metricCurvatureNumerator (roundMetric m) q u v := by
  letI : RiemannianBundle (fun z : Compact.HopfSphere m => TangentSpace (𝓡 (2*m+1)) z) :=
    ⟨(roundMetric m).toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle (roundMetric m)
  have hC : (roundMetric m).IsConstantCurvatureTensor 1 :=
    TauCeti.isConstantCurvatureTensor_sphereRoundMetric_ofLE
  have h := (roundMetric m).isConstantCurvatureTensor_iff 1 |>.mp hC q u v v
  change 0 ≤ inner ℝ ((leviCivitaConnection (𝓡 (2*m+1)) (Compact.HopfSphere m)).curvatureTensor q u v v) u
  rw [h, one_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [real_inner_comm u v]
  exact sub_nonneg.mpr (by nlinarith only [real_inner_mul_inner_self_le u v])

/-- The actual global comparison curvature numerator is nonnegative,
including at both poles and at all dependent tangent pairs. -/
theorem riemannianMetric_curvatureNumerator_nonneg {S : ℝ} {p m : ℕ} (hS : 0 < S) :
    ∀ q : Manifold p m, ∀ u v : TangentSpace (model p m) q,
      0 ≤ Geometry.metricCurvatureNumerator (riemannianMetric p m S hS) q u v := by
  apply Compact.curvatureNumerator_nonneg_extension (riemannianMetric p m S hS)
  intro q hq u v
  obtain ⟨a,ha,rfl⟩ := Compact.meridianSphereMap_covers_awayFromPoles hS q hq
  let b : PolePolar S p := (⟨a.1.1,ha⟩,a.2)
  have h1 : 0 ≤ Geometry.metricCurvatureNumerator (poleMetric p S hS) (poleMap b) u.1 v.1 := by
    obtain ⟨u',hu⟩ := (poleMap_isInvertible hS b).surjective u.1
    obtain ⟨v',hv⟩ := (poleMap_isInvertible hS b).surjective v.1
    rw [← hu, ← hv, Geometry.metricCurvatureNumerator_mfderiv
      (poleWarpMetric p S hS) (poleMetric p S hS) (poleMap_isLocalRiemannianIsometry hS)]
    exact poleWarpMetric_curvatureNumerator_nonneg hS b u' v'
  have h2 := roundMetric_curvatureNumerator_nonneg a.1.2 u.2 v.2
  rw [riemannianMetric, Geometry.metricCurvatureNumerator_prod]
  simp only [tangentSpaceProdEquiv_apply]
  exact add_nonneg h1 h2

/-- Actual global sectional curvature of k_S is nonnegative. -/
theorem riemannianMetric_sectional_nonneg {S : ℝ} {p m : ℕ} (hS : 0 < S)
    (q : Manifold p m) (u v : TangentSpace (model p m) q) :
    0 ≤ Geometry.metricSectionalCurvature (riemannianMetric p m S hS) q u v :=
  Geometry.metricSectional_nonneg_of_numerator _ (riemannianMetric_curvatureNumerator_nonneg hS q u v)

end
end RicciVerification.Comparison
