module

public import RicciVerification.AxialDeterminant
public import RicciVerification.CompactMetricCoordinates
public import RicciVerification.ComparisonMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
import Mathlib.Tactic.Ring

/-! Exact relative volume density of the actual compact metric against the
actual latitude-pole times round-Hopf comparison metric. Both tensors are
global, so the computation includes the pole fibres. The reference Hopf
bilinear form is the actual round metric, not the default chart-coordinate
inner product. Canonical determinant ratios and the rank-one lemma are
attributed in AxialDeterminant; relative density is Tau Ceti, Apache 2.0. -/
@[expose] public section
open Bundle TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1400000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem density_round_inner {m : ℕ} (z : HopfSphere m)
    (v w : TangentSpace (𝓡 (2*m+1)) z) :
    (Comparison.roundMetric m).inner z v w =
      inner ℝ (mvfderiv (𝓡 (2*m+1)) (Subtype.val : HopfSphere m → HopfAmbient m) z v)
        (mvfderiv (𝓡 (2*m+1)) (Subtype.val : HopfSphere m → HopfAmbient m) z w) := by
  rw [Comparison.roundMetric, ContMDiffRiemannianMetric.ofLE_inner]
  exact TauCeti.sphereRoundMetric_inner z v w

 theorem density_circle_unit {m : ℕ} (z : HopfSphere m) :
    (Comparison.roundMetric m).inner z (hopfCircleTangent z) (hopfCircleTangent z) = 1 := by
  rw [density_round_inner, hopfCircleTangent_inclusion]
  exact hopfCircle_inner_self z

 theorem density_contact_circle {p m : ℕ} (q : Manifold p m)
    (v : TangentSpace (model p m) q) :
    η (inclusion q) (mvfderiv (model p m) inclusion q v) =
      (Comparison.roundMetric m).inner q.2 (hopfCircleTangent q.2) v.2 := by
  rw [η_apply, inclusion_mvfderiv, density_round_inner, hopfCircleTangent_inclusion]
  rfl

 theorem density_reference_form {p m : ℕ} {S : ℝ} (hS : 0<S) (q : Manifold p m) :
    ((Comparison.riemannianMetric p m S hS).inner q).toBilinForm =
      BilinForm.congr (tangentSpaceProdEquiv (I := 𝓡 (p+1)) (J := 𝓡 (2*m+1)) q).toLinearEquiv.symm
        ((((Comparison.poleMetric p S hS).inner q.1).toBilinForm).prod
          (((Comparison.roundMetric m).inner q.2).toBilinForm)) := by
  ext v w
  change (Comparison.riemannianMetric p m S hS).inner q v w = _
  rw [Comparison.riemannianMetric, ContMDiffRiemannianMetric.prodTangentSpace_inner]
  rw [BilinForm.congr_apply, BilinForm.prod_apply]
  rfl

 theorem density_target_form {p m : ℕ} {S : ℝ} (hS : 0<S) (q : Manifold p m) :
    ((riemannianMetric p m S hS).inner q).toBilinForm =
      BilinForm.congr (tangentSpaceProdEquiv (I := 𝓡 (p+1)) (J := 𝓡 (2*m+1)) q).toLinearEquiv.symm
        ((((Comparison.poleMetric p S hS).inner q.1).toBilinForm).prod
          (Volume.axialForm (((Comparison.roundMetric m).inner q.2).toBilinForm)
            (hopfCircleTangent q.2) (αSquared S (inclusion q)) (βSquared S (inclusion q)))) := by
  ext v w
  change (riemannianMetric p m S hS).inner q v w = _
  rw [riemannianMetric_inner, tensor_on_spheres]
  rw [BilinForm.congr_apply, BilinForm.prod_apply, Volume.axialForm_apply]
  simp only [LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, tangentSpaceProdEquiv_apply]
  change _ = (Comparison.poleMetric p S hS).inner q.1 v.1 w.1 +
    (αSquared S (inclusion q) * (Comparison.roundMetric m).inner q.2 v.2 w.2 +
      (βSquared S (inclusion q) - αSquared S (inclusion q)) *
        ((Comparison.roundMetric m).inner q.2 (hopfCircleTangent q.2) v.2 *
          (Comparison.roundMetric m).inner q.2 (hopfCircleTangent q.2) w.2))
  rw [Comparison.poleMetric_inner, Comparison.poleTensor_apply,
    density_round_inner, ← density_contact_circle q v, ← density_contact_circle q w]
  simp only [inclusion_mvfderiv]
  have hd : D S (inclusion q) = D S ((q.1 : PoleAmbient p),(0 : HopfAmbient 0)) := rfl
  have hk : K S (inclusion q) = K S ((q.1 : PoleAmbient p),(0 : HopfAmbient 0)) := rfl
  rw [hd,hk]
  ring

 theorem density_pole_nondegenerate {p : ℕ} {S : ℝ} (hS : 0<S) (q : PoleSphere p) :
    ((Comparison.poleMetric p S hS).inner q).toBilinForm.Nondegenerate := by
  apply (BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis ℝ _)).2
  exact (Module.Basis.det_bilinFormToMatrix_pos _
    ((Comparison.poleMetric p S hS).symm q) ((Comparison.poleMetric p S hS).pos q)).ne'

 theorem density_round_nondegenerate {m : ℕ} (q : HopfSphere m) :
    ((Comparison.roundMetric m).inner q).toBilinForm.Nondegenerate := by
  apply (BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis ℝ _)).2
  exact (Module.Basis.det_bilinFormToMatrix_pos _
    ((Comparison.roundMetric m).symm q) ((Comparison.roundMetric m).pos q)).ne'

 theorem relative_hopf_density {p m : ℕ} {S : ℝ} (hS : 0<S) (q : Manifold p m) :
    (Comparison.riemannianMetric p m S hS).relativeVolumeDensity
        (riemannianMetric p m S hS) q =
      (αSquared S (inclusion q))^m * Real.sqrt (βSquared S (inclusion q)) := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (2*m+1)) q.2) = 2*m+1 :=
    (tangentSpaceCastModel (𝓡 (2*m+1)) q.2).toLinearEquiv.finrank_eq.trans (by simp)
  rw [ContMDiffRiemannianMetric.relativeVolumeDensity_def,
    density_reference_form, density_target_form, BilinForm.detRatio_congr,
    Volume.detRatio_prod_axialForm _ (density_pole_nondegenerate hS q.1)
      _ (density_round_nondegenerate q.2) _ (density_circle_unit q.2) m hdim]
  have hpow : (αSquared S (inclusion q))^(2*m) = ((αSquared S (inclusion q))^m)^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (αSquared_pos hS (inclusion q)).le m)]

end
end RicciVerification.Compact

#print axioms RicciVerification.Compact.density_round_inner
#print axioms RicciVerification.Compact.density_circle_unit
#print axioms RicciVerification.Compact.density_contact_circle
#print axioms RicciVerification.Compact.density_reference_form
#print axioms RicciVerification.Compact.density_target_form
#print axioms RicciVerification.Compact.density_pole_nondegenerate
#print axioms RicciVerification.Compact.density_round_nondegenerate
#print axioms RicciVerification.Compact.relative_hopf_density
