module

public import RicciVerification.PointedPoleCoordinates
public import RicciVerification.ComparisonMetric
public import RicciVerification.PointedMetricFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual Cartesian pullback of the compact pole block, including its
axis. The genuine native meridian differential gives the off-axis
identity on a spanning polar frame. Equality extends to the axis by
continuity of the actual Frechet pullback and the smooth rationalized
coefficients. No pullback, curvature or convergence identity is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.angularDimension

 def polePullback {p : ℕ} (S : ℝ) (x : Cartesian.AngularAmbient p) :
    Cartesian.AngularAmbient p →L[ℝ] Cartesian.AngularAmbient p →L[ℝ] ℝ :=
    (Comparison.poleTensor S (poleMap S x)).bilinearComp
      (fderiv ℝ (poleMap S) x) (fderiv ℝ (poleMap S) x)

 def poleIdentityPairing (p : ℕ) :
    Cartesian.AngularAmbient p →L[ℝ] Cartesian.AngularAmbient p →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (Cartesian.AngularAmbient p))
      (ContinuousLinearMap.id ℝ (Cartesian.AngularAmbient p))

 def poleFamily {p : ℕ} (t : ℝ) (x : Cartesian.AngularAmbient p) :
    Cartesian.AngularAmbient p →L[ℝ] Cartesian.AngularAmbient p →L[ℝ] ℝ :=
    PoleRegularity.jointD (t,x) • poleIdentityPairing p+
      PoleRegularity.jointK (t,x) • Cartesian.squareCovector (innerSL ℝ x)

 theorem poleFamily_apply {p : ℕ} (t : ℝ) (x v w : Cartesian.AngularAmbient p) :
    poleFamily t x v w = PoleRegularity.jointD (t,x)*inner ℝ v w+
      PoleRegularity.jointK (t,x)*(inner ℝ x v*inner ℝ x w) := by
  simp [poleFamily,poleIdentityPairing,Cartesian.squareCovector,ContinuousLinearMap.bilinearComp_apply]

 theorem polePullback_contDiff (p : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@polePullback p S) := by
  have hf := poleMap_contDiff p S
  have hd : ContDiff ℝ ∞ (fderiv ℝ (@poleMap p S)) := hf.fderiv_right (by simp)
  have hg := (Comparison.poleTensor_contDiff p S).comp hf
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [polePullback,ContinuousLinearMap.bilinearComp_apply]
  exact (hg.clm_apply (hd.clm_apply contDiff_const)).clm_apply (hd.clm_apply contDiff_const)

 theorem poleFamily_contDiff (p : ℕ) (t : ℝ) : ContDiff ℝ ∞ (@poleFamily p t) := by
  have hc : ContDiff ℝ ∞ (fun x : Cartesian.AngularAmbient p => (t,x)) :=
    contDiff_const.prodMk contDiff_id
  have hD := PoleRegularity.contDiff_jointD.comp hc
  have hK := PoleRegularity.contDiff_jointK.comp hc
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [poleFamily_apply]
  exact (hD.mul contDiff_const).add (hK.mul
    ((contDiff_id.inner ℝ contDiff_const).mul (contDiff_id.inner ℝ contDiff_const)))

 theorem euclideanPolar_norm_sq {p : ℕ} (a : Compact.LatitudeDomain p) :
    ‖euclideanPolar a‖^2 = a.1^2 := by
  simp [euclideanPolar,norm_smul,Real.norm_eq_abs,Cartesian.unitSphere_norm,sq_abs]

 theorem radialScale_euclideanPolar {p : ℕ} (S : ℝ) (a : Compact.LatitudeDomain p) :
    PoleRegularity.radialScale (S⁻¹,euclideanPolar a) = Real.sinc (S⁻¹*a.1) := by
  have ha : PoleRegularity.argument (S⁻¹,euclideanPolar a) = (S⁻¹*a.1)^2 := by
    simp only [PoleRegularity.argument,euclideanPolar_norm_sq,mul_pow]
  rw [PoleRegularity.radialScale,ha,PoleRegularity.sigma_sq]

 theorem radialScale_radius {p : ℕ} {S : ℝ} (hS : 0 < S) (a : Compact.LatitudeDomain p) :
    a.1*PoleRegularity.radialScale (S⁻¹,euclideanPolar a) = Compact.meridianRadius S a.1 := by
  rw [radialScale_euclideanPolar]
  have h := PoleRegularity.real_mul_sinc (S⁻¹*a.1)
  unfold Compact.meridianRadius Compact.θ
  calc
    a.1*Real.sinc (S⁻¹*a.1) = S*((S⁻¹*a.1)*Real.sinc (S⁻¹*a.1)) := by
      field_simp [hS.ne']
    _ = _ := by rw [h]

 theorem jointU_euclideanPolar {p : ℕ} {S : ℝ} (hS : 0 < S) (a : Compact.LatitudeDomain p) :
    PoleRegularity.jointU (S⁻¹,euclideanPolar a) = paperU (Compact.meridianRadius S a.1) := by
  rw [←radialScale_radius hS a]
  simp only [PoleRegularity.jointU,euclideanPolar_norm_sq,paperU]
  ring

 theorem jointD_euclideanPolar {p : ℕ} {S : ℝ} (hS : 0 < S) (a : Compact.LatitudeDomain p) :
    PoleRegularity.jointD (S⁻¹,euclideanPolar a)*a.1^2 =
      paperF (Compact.meridianRadius S a.1)^2 := by
  rw [PoleRegularity.jointD,jointU_euclideanPolar hS,Cartesian.paperF_square]
  have hu := paperU_pos (Compact.meridianRadius S a.1)
  rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring,Real.rpow_neg hu.le,←Real.sqrt_eq_rpow]
  rw [←radialScale_radius hS a]
  ring

 theorem polePullback_polar {p : ℕ} {S : ℝ} (hS : 0 < S) (a : Compact.LatitudeDomain p)
    (v w : TangentSpace (Compact.latitudeModel p) a) :
    polePullback S (euclideanPolar a)
      (mvfderiv (Compact.latitudeModel p) euclideanPolar a v)
      (mvfderiv (Compact.latitudeModel p) euclideanPolar a w) =
      v.1*w.1+paperF (Compact.meridianRadius S a.1)^2*
        inner ℝ (Cartesian.sphereInclusionTangent a.2 v.2) (Cartesian.sphereInclusionTangent a.2 w.2) := by
  rw [polePullback,ContinuousLinearMap.bilinearComp_apply,poleMap_polar_mvfderiv,
    poleMap_polar_mvfderiv,poleMap_polar,Comparison.poleTensor_apply]
  exact Compact.latitudeDerivative_pole_pairing hS.ne' a.1 v.1 w.1 a.2 (0 : Compact.HopfAmbient 0)
    (Cartesian.sphereInclusionTangent a.2 v.2) (Cartesian.sphereInclusionTangent a.2 w.2)
    (Compact.angularTangent_inner_radial a.2 v.2) (Compact.angularTangent_inner_radial a.2 w.2)

 theorem poleFamily_polar {p : ℕ} {S : ℝ} (hS : 0 < S) (a : Compact.LatitudeDomain p)
    (v w : TangentSpace (Compact.latitudeModel p) a) :
    poleFamily S⁻¹ (euclideanPolar a)
      (mvfderiv (Compact.latitudeModel p) euclideanPolar a v)
      (mvfderiv (Compact.latitudeModel p) euclideanPolar a w) =
      v.1*w.1+paperF (Compact.meridianRadius S a.1)^2*
        inner ℝ (Cartesian.sphereInclusionTangent a.2 v.2) (Cartesian.sphereInclusionTangent a.2 w.2) := by
  have hu : inner ℝ (a.2 : Cartesian.AngularAmbient p) (a.2 : Cartesian.AngularAmbient p) = 1 := by
    rw [real_inner_self_eq_norm_sq,Cartesian.unitSphere_norm,one_pow]
  have hv := Compact.angularTangent_inner_radial a.2 v.2
  have hw := Compact.angularTangent_inner_radial a.2 w.2
  have hv' : inner ℝ (Cartesian.sphereInclusionTangent a.2 v.2) (a.2 : Cartesian.AngularAmbient p) = 0 := by
    rw [real_inner_comm]; exact hv
  have hh := PoleRegularity.jointD_add_jointK (S⁻¹,euclideanPolar a)
  rw [euclideanPolar_norm_sq] at hh
  have hf := jointD_euclideanPolar hS a
  rw [poleFamily_apply,euclideanPolar_mvfderiv,euclideanPolar_mvfderiv]
  simp only [euclideanPolar,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hu,hv,hw,hv',mul_zero,zero_mul,zero_add,add_zero]
  calc
    _ = (PoleRegularity.jointD (S⁻¹,euclideanPolar a)+
      PoleRegularity.jointK (S⁻¹,euclideanPolar a)*a.1^2)*(v.1*w.1)+
      (PoleRegularity.jointD (S⁻¹,euclideanPolar a)*a.1^2)*
        inner ℝ (Cartesian.sphereInclusionTangent a.2 v.2) (Cartesian.sphereInclusionTangent a.2 w.2) := by
          dsimp only [euclideanPolar]
          ring
    _ = _ := by rw [hh,hf,one_mul]

 theorem polePullback_eq_nonzero {p : ℕ} {S : ℝ} (hS : 0 < S)
    (x : Cartesian.AngularAmbient p) (hx : x ≠ 0) : polePullback S x = poleFamily S⁻¹ x := by
  obtain ⟨a,ha,he⟩ := euclideanPolar_covers x hx
  subst x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v',hv'⟩ := euclideanPolar_mvfderiv_surjective a ha v
  obtain ⟨w',hw'⟩ := euclideanPolar_mvfderiv_surjective a ha w
  rw [←hv',←hw',polePullback_polar hS,poleFamily_polar hS]

/-- The actual Cartesian pole pullback equals its joint smooth formula
at every point, including the contracting polar axis. -/
 theorem polePullback_eq {p : ℕ} {S : ℝ} (hS : 0 < S) (x : Cartesian.AngularAmbient p) :
    polePullback S x = poleFamily S⁻¹ x := by
  have hc : IsClosed {y : Cartesian.AngularAmbient p | polePullback S y = poleFamily S⁻¹ y} :=
    isClosed_eq (polePullback_contDiff p S).continuous (poleFamily_contDiff p S⁻¹).continuous
  have hs : {y : Cartesian.AngularAmbient p | y ≠ 0} ⊆
      {y | polePullback S y = poleFamily S⁻¹ y} := fun y hy => polePullback_eq_nonzero hS y hy
  have hd : Dense {y : Cartesian.AngularAmbient p | y ≠ 0} := by
    convert dense_compl_singleton (0 : Cartesian.AngularAmbient p) using 1
    ext y
    simp
  exact (closure_minimal hs hc) (hd x)

#print axioms jointD_euclideanPolar
#print axioms polePullback_polar
#print axioms poleFamily_polar
#print axioms polePullback_eq

end
end RicciVerification.Pointed
