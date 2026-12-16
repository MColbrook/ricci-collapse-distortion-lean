module

public import RicciVerification.RicciTransport
public import RicciVerification.ActualCoefficients
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Actual Ricci tensor of the paper's genuine sphere-warped metric, on its
positive-radius domain. The base tensor and all scalar differential
operators are transported from the already constructed metric; the sphere
Ricci tensor and warped-product transformation law are imported checked
proofs from Tau Ceti (copyright 2026 The Tau Ceti contributors, Apache-2.0,
commit c7c4564a2d2b8569c6b0b754ab2de02515355909).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open Bundle Manifold CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

namespace RicciVerification.Cartesian

noncomputable section

attribute [local instance] warpedBaseRiemannianBundle warpedPolarRiemannianBundle

local instance warpedRicciSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (AngularAmbient p) = p + 1) := ⟨by simp [AngularAmbient]⟩

local instance warpedRicciBaseSmooth (m : ℕ) :
    IsContMDiffRiemannianBundle (warpedBaseModel m) ∞ (ℝ × GroupCoordinates m)
      (fun a : WarpedBase m ↦ TangentSpace (warpedBaseModel m) a) :=
  Bundle.instIsContMDiffRiemannianBundle (warpedBaseMetric m)

local instance warpedRicciPolarSmooth (p m : ℕ) :
    IsContMDiffRiemannianBundle (warpedPolarModel p m) ∞
      ((ℝ × GroupCoordinates m) × EuclideanSpace ℝ (Fin p))
      (fun a : WarpedPolarDomain p m ↦ TangentSpace (warpedPolarModel p m) a) :=
  Bundle.instIsContMDiffRiemannianBundle (warpedRiemannianMetric p m)

local instance warpedRicciBaseSmoothOne (m : ℕ) :
    IsContMDiffRiemannianBundle (warpedBaseModel m) 1 (ℝ × GroupCoordinates m)
      (fun a : WarpedBase m ↦ TangentSpace (warpedBaseModel m) a) := by
  haveI := warpedRicciBaseSmooth m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local instance warpedRicciPolarSmoothOne (p m : ℕ) :
    IsContMDiffRiemannianBundle (warpedPolarModel p m) 1
      ((ℝ × GroupCoordinates m) × EuclideanSpace ℝ (Fin p))
      (fun a : WarpedPolarDomain p m ↦ TangentSpace (warpedPolarModel p m) a) := by
  haveI := warpedRicciPolarSmooth p m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

theorem roundSphere_ricciTensor {p : ℕ} (a : RoundSphere p)
    (u v : TangentSpace (𝓡 p) a) :
    (leviCivitaConnection (𝓡 p) (RoundSphere p)).ricciTensor a u v =
      ((p : ℝ) - 1) * roundBilinearForm a u v := by
  rw [TauCeti.ricciTensor_sphere]
  rw [TauCeti.inner_tangentSpace_sphere]
  rfl

/-- Full bilinear expression, using coefficients of the actual unscaled
Heisenberg frame and the genuine canonical round angular pairing. -/
def warpedRicciForm {p m : ℕ} (a : WarpedPolarDomain p m)
    (v w : TangentSpace (warpedPolarModel p m) a) : ℝ :=
  let r : ℝ := a.1.1
  let c := warpedBaseCoeff a.1 v.1
  let d := warpedBaseCoeff a.1 w.1
  radialDerivativeExpression m p r * c.1 * d.1 +
    horizontalDerivativeExpression m p r * (paperA r) ^ 2 * WarpedHeisenberg.horizontal c d +
    centralDerivativeExpression m p r * (paperB r) ^ 2 * c.2.2.2 * d.2.2.2 +
    sphericalDerivativeExpression m p r * (paperF r) ^ 2 * roundBilinearForm a.2 v.2 w.2

/-- The complete actual Ricci tensor on the positive-radius polar domain.
Mixed entries vanish as part of this single bilinear identity. -/
theorem warpedRiemannianMetric_ricciTensor_eq {p m : ℕ} (hm : m = 1 ∨ m = 2)
    (a : WarpedPolarDomain p m) (v w : TangentSpace (warpedPolarModel p m) a) :
    (warpedRiemannianMetric p m).ricciTensor a v w = warpedRicciForm a v w := by
  rw [(warpedRiemannianMetric p m).ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl) a]
  rw [(isWarpedProduct_paper p m).ricciTensor_eq (sphereWarp_contMDiff m) a v w]
  simp only [tangentSpaceProdEquiv_apply]
  rw [ricciTensor_warpedBase hm, hessian_sphereWarp, laplaceBeltrami_sphereWarp,
    norm_sq_mgradient_sphereWarp, roundSphere_ricciTensor]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) : ℝ) = (p : ℝ) := by simp
  rw [hdim]
  rw [TauCeti.inner_tangentSpace_sphere]
  change
    WarpedHeisenberg.ricciForm
        (paperA (a.1.1 : ℝ)) (deriv paperA (a.1.1 : ℝ))
        (deriv (deriv paperA) (a.1.1 : ℝ)) (paperB (a.1.1 : ℝ))
        (deriv paperB (a.1.1 : ℝ)) (deriv (deriv paperB) (a.1.1 : ℝ))
        (warpedBaseCoeff a.1 v.1) (warpedBaseCoeff a.1 w.1) -
      (p : ℝ) / paperF (a.1.1 : ℝ) *
        (deriv (deriv paperF) (a.1.1 : ℝ) * (warpedBaseCoeff a.1 v.1).1 *
            (warpedBaseCoeff a.1 w.1).1 +
          (paperA (a.1.1 : ℝ) * deriv paperA (a.1.1 : ℝ) * deriv paperF (a.1.1 : ℝ)) *
            WarpedHeisenberg.horizontal (warpedBaseCoeff a.1 v.1) (warpedBaseCoeff a.1 w.1) +
          (paperB (a.1.1 : ℝ) * deriv paperB (a.1.1 : ℝ) * deriv paperF (a.1.1 : ℝ)) *
            (warpedBaseCoeff a.1 v.1).2.2.2 * (warpedBaseCoeff a.1 w.1).2.2.2) +
      ((p : ℝ) - 1) * roundBilinearForm a.2 v.2 w.2 -
      (paperF (a.1.1 : ℝ) *
          (deriv (deriv paperF) (a.1.1 : ℝ) +
            2 * (m : ℝ) * (deriv paperA (a.1.1 : ℝ) / paperA (a.1.1 : ℝ)) *
              deriv paperF (a.1.1 : ℝ) +
            (deriv paperB (a.1.1 : ℝ) / paperB (a.1.1 : ℝ)) * deriv paperF (a.1.1 : ℝ)) +
        ((p : ℝ) - 1) * (deriv paperF (a.1.1 : ℝ)) ^ 2) * roundBilinearForm a.2 v.2 w.2 = _
  unfold warpedRicciForm WarpedHeisenberg.ricciForm radialDerivativeExpression
    horizontalDerivativeExpression centralDerivativeExpression sphericalDerivativeExpression
  dsimp
  field_simp [(paperA_pos (a.1.1 : ℝ)).ne', (paperB_pos (a.1.1 : ℝ)).ne',
    (paperF_pos a.1.1.property).ne']
  ring

theorem roundBilinearForm_nonneg {p : ℕ} (a : RoundSphere p)
    (v : TangentSpace (𝓡 p) a) : 0 ≤ roundBilinearForm a v v := by
  by_cases hv : v = 0
  · simp [hv, roundBilinearForm]
  · exact (roundBilinearForm_positive a v hv).le

theorem horizontal_nonneg {m : ℕ} (c : WarpedHeisenberg.Coeff m) :
    0 ≤ WarpedHeisenberg.horizontal c c := by
  unfold WarpedHeisenberg.horizontal
  apply Finset.sum_nonneg
  intro i _
  nlinarith only [sq_nonneg (c.2.1 i), sq_nonneg (c.2.2.1 i)]

/-- Quantitative actual Ricci lower bound, uniform in dimension and all
positive radii. Its positive continuous scale is suitable for axis extension. -/
theorem warpedRiemannianMetric_ricciTensor_lower {p m : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (a : WarpedPolarDomain p m) (v : TangentSpace (warpedPolarModel p m) a) :
    derivativeMargin (a.1.1 : ℝ) * (warpedRiemannianMetric p m).inner a v v ≤
      (warpedRiemannianMetric p m).ricciTensor a v v := by
  let r : ℝ := a.1.1
  let c := warpedBaseCoeff a.1 v.1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm2 : (m : ℝ) ≤ 2 := by rcases hm with rfl | rfl <;> norm_num
  have hp9 : (9 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨hR, hH, hZ, hS⟩ := derivativeExpressions_uniform_lower
    (show 0 < r from a.1.1.property) hm0 hm2 hp9
  have hR' := mul_le_mul_of_nonneg_right hR (sq_nonneg c.1)
  have hH' := mul_le_mul_of_nonneg_right hH
    (mul_nonneg (sq_nonneg (paperA r)) (horizontal_nonneg c))
  have hZ' := mul_le_mul_of_nonneg_right hZ
    (mul_nonneg (sq_nonneg (paperB r)) (sq_nonneg c.2.2.2))
  have hS' := mul_le_mul_of_nonneg_right hS
    (mul_nonneg (sq_nonneg (paperF r)) (roundBilinearForm_nonneg a.2 v.2))
  rw [warpedRiemannianMetric_ricciTensor_eq hm, warpedRiemannianMetric_inner,
    warpedBaseMetric_eq_coeff]
  change derivativeMargin r *
      (c.1 * c.1 + (paperA r) ^ 2 * WarpedHeisenberg.horizontal c c +
        (paperB r) ^ 2 * c.2.2.2 * c.2.2.2 +
        (paperF r) ^ 2 * roundBilinearForm a.2 v.2 v.2) ≤
    radialDerivativeExpression m p r * c.1 * c.1 +
      horizontalDerivativeExpression m p r * (paperA r) ^ 2 * WarpedHeisenberg.horizontal c c +
      centralDerivativeExpression m p r * (paperB r) ^ 2 * c.2.2.2 * c.2.2.2 +
      sphericalDerivativeExpression m p r * (paperF r) ^ 2 * roundBilinearForm a.2 v.2 v.2
  nlinarith only [hR', hH', hZ', hS']

theorem warpedRiemannianMetric_ricciTensor_positive {p m : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (a : WarpedPolarDomain p m) (v : TangentSpace (warpedPolarModel p m) a) (hv : v ≠ 0) :
    0 < (warpedRiemannianMetric p m).ricciTensor a v v :=
  lt_of_lt_of_le (mul_pos (derivativeMargin_pos _) ((warpedRiemannianMetric p m).pos a v hv))
    (warpedRiemannianMetric_ricciTensor_lower hp hm a v)

#print axioms warpedRiemannianMetric_ricciTensor_eq
#print axioms warpedRiemannianMetric_ricciTensor_lower
#print axioms warpedRiemannianMetric_ricciTensor_positive

end
end RicciVerification.Cartesian
