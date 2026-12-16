module

public import RicciVerification.CompactBaseRicci
public import RicciVerification.CompactBaseHessian
public import RicciVerification.CompactMeridianBounds
public import RicciVerification.WarpedCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Full actual Ricci tensor of the compact positive-meridian warped metric.
The base curvature, Hessian, Laplacian and gradient norm are supplied by
separately checked genuine metric computations. No Ricci formula is an
assumption. The four displayed entries are the source's actual warp
expressions, including every mixed component. -/

@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] hopfDimension

local instance compactRicciAngularDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p) = p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

theorem compactRound_inner {p : ℕ} (x : Cartesian.RoundSphere p)
    (u v : TangentSpace (𝓡 p) x) :
    Cartesian.roundBilinearForm x u v = inner ℝ u v := by
  exact (TauCeti.inner_tangentSpace_sphere x u v).symm

def compactWarpedRicciForm {S : ℝ} {p m : ℕ} (a : OpenPolar S p m)
    (v w : TangentSpace (openPolarModel p m) a) : ℝ :=
  meridianRadialExpression m p S a.1.1 * v.1.1*w.1.1 +
  meridianHorizontalExpression m p S a.1.1 * globalHorizontalWeight S a.1.1 *
    hopfHorizontalForm a.1.2 v.1.2 w.1.2 +
  meridianCentralExpression m p S a.1.1 * globalVerticalWeight S a.1.1 *
    hopfOneForm a.1.2 v.1.2 * hopfOneForm a.1.2 w.1.2 +
  meridianSphericalExpression m p S a.1.1 * (globalSphereWarp S a.1.1)^2 *
    Cartesian.roundBilinearForm a.2 v.2 w.2

theorem horizontal_half_derivative {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (globalHorizontalWeight S) s/2 = globalHorizontalWeight S s *
      (deriv (meridianWarp paperA S) s/meridianWarp paperA S s) := by
  have h := globalHorizontalWeight_half_log hS s
  calc
    _ = (deriv (globalHorizontalWeight S) s/(2*globalHorizontalWeight S s)) *
        globalHorizontalWeight S s := by field_simp [(globalHorizontalWeight_pos hS s).ne']
    _ = _ := by rw [h]; ring

theorem vertical_half_derivative {S : ℝ} (hS : 0 < S) (s : ℝ) :
    deriv (globalVerticalWeight S) s/2 = globalVerticalWeight S s *
      (deriv (meridianWarp (cappedB S) S) s/meridianWarp (cappedB S) S s) := by
  have h := globalVerticalWeight_half_log hS s
  calc
    _ = (deriv (globalVerticalWeight S) s/(2*globalVerticalWeight S s)) *
        globalVerticalWeight S s := by field_simp [(globalVerticalWeight_pos hS s).ne']
    _ = _ := by rw [h]; ring

/-- Genuine full compact warped Ricci tensor on the complement of the poles. -/
theorem warpedMetric_ricciTensor_eq {S : ℝ} {p m : ℕ} (hS : 0 < S)
    (a : OpenPolar S p m) (v w : TangentSpace (openPolarModel p m) a) :
    (warpedMetric S p m hS).ricciTensor a v w = compactWarpedRicciForm a v w := by
  letI := baseRiemannianBundle S m hS
  letI := polarRiemannianBundle S p m hS
  letI : IsContMDiffRiemannianBundle (openBaseModel m) ∞
      (ℝ × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : OpenBase S m => TangentSpace (openBaseModel m) q) :=
    Bundle.instIsContMDiffRiemannianBundle (baseMetric S m hS)
  letI : IsContMDiffRiemannianBundle (openPolarModel p m) ∞
      ((ℝ × EuclideanSpace ℝ (Fin (2*m+1))) × EuclideanSpace ℝ (Fin p))
      (fun q : OpenPolar S p m => TangentSpace (openPolarModel p m) q) :=
    Bundle.instIsContMDiffRiemannianBundle (warpedMetric S p m hS)
  letI : IsContMDiffRiemannianBundle (openBaseModel m) 1
      (ℝ × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : OpenBase S m => TangentSpace (openBaseModel m) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (openPolarModel p m) 1
      ((ℝ × EuclideanSpace ℝ (Fin (2*m+1))) × EuclideanSpace ℝ (Fin p))
      (fun q : OpenPolar S p m => TangentSpace (openPolarModel p m) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hbase : (leviCivitaConnection (openBaseModel m) (OpenBase S m)).ricciTensor
      a.1 v.1 w.1 = baseRicciMeridianForm a.1 v.1 w.1 := by
    rw [← (baseMetric S m hS).ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl) a.1,
      baseMetric_ricciTensor hS]
  have hhess : hessian (openBaseModel m) sphereWarp a.1 v.1 w.1 =
      deriv (deriv (globalSphereWarp S)) a.1.1 * v.1.1*w.1.1 +
      deriv (globalSphereWarp S) a.1.1 *
        (globalHorizontalWeight S a.1.1 *
          (deriv (meridianWarp paperA S) a.1.1/meridianWarp paperA S a.1.1) *
            hopfHorizontalForm a.1.2 v.1.2 w.1.2 +
          globalVerticalWeight S a.1.1 *
            (deriv (meridianWarp (cappedB S) S) a.1.1/meridianWarp (cappedB S) S a.1.1) *
              (hopfOneForm a.1.2 v.1.2*hopfOneForm a.1.2 w.1.2)) := by
    change Berger.metricHessian (baseMetric S m hS) sphereWarp a.1 v.1 w.1 = _
    rw [metricHessian_sphereWarp hS, horizontal_half_derivative hS, vertical_half_derivative hS]
  have hlap : laplaceBeltrami (openBaseModel m) sphereWarp a.1 =
      deriv (deriv (globalSphereWarp S)) a.1.1 +
      (2*(m : ℝ)*(deriv (meridianWarp paperA S) a.1.1/meridianWarp paperA S a.1.1) +
        deriv (meridianWarp (cappedB S) S) a.1.1/meridianWarp (cappedB S) S a.1.1) *
          deriv (globalSphereWarp S) a.1.1 := by
    change Berger.metricLaplacian (baseMetric S m hS) sphereWarp a.1 = _
    rw [metricLaplacian_sphereWarp hS, globalHorizontalWeight_half_log hS,
      globalVerticalWeight_half_log hS]
  have hgrad : ‖mgradient (openBaseModel m) sphereWarp a.1‖^2 =
      (deriv (globalSphereWarp S) a.1.1)^2 := by
    change Berger.metricGradientNormSq (baseMetric S m hS) sphereWarp a.1 = _
    exact metricGradientNormSq_sphereWarp hS a.1
  rw [(warpedMetric S p m hS).ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl) a]
  rw [(isWarpedProduct_compact S p m hS).ricciTensor_eq (sphereWarp_contMDiff S m) a v w]
  simp only [tangentSpaceProdEquiv_apply]
  rw [hbase, hhess, hlap, hgrad, Cartesian.roundSphere_ricciTensor]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) : ℝ) = (p : ℝ) := by simp
  rw [hdim, ← compactRound_inner]
  have hr : 0 < meridianRadius S a.1.1 := mul_pos hS (meridian_sin_pos hS a.1.1.property)
  unfold compactWarpedRicciForm baseRicciMeridianForm
    meridianRadialExpression meridianHorizontalExpression meridianCentralExpression meridianSphericalExpression
  have hFfun : globalSphereWarp S = meridianWarp paperF S := rfl
  have hφ : sphereWarp a.1 = meridianWarp paperF S a.1.1 := rfl
  simp only [hFfun, hφ]
  field_simp [show meridianWarp paperA S a.1.1 ≠ 0 from (paperA_pos _).ne',
    show meridianWarp (cappedB S) S a.1.1 ≠ 0 from (cappedB_pos hS _).ne',
    show meridianWarp paperF S a.1.1 ≠ 0 from (paperF_pos hr).ne']
  <;> ring

#print axioms horizontal_half_derivative
#print axioms vertical_half_derivative
#print axioms warpedMetric_ricciTensor_eq

end
end RicciVerification.Compact
