module

public import RicciVerification.WarpedMetric
public import RicciVerification.ReducedHessian
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import Mathlib.Tactic.Ring

/-!
# Actual curvature and scalar transport through positive radial coordinates

All transports use genuine local Riemannian isometries of the exact metrics.
The base Ricci tensor, Hessian, gradient and Laplacian have already been
computed for the actual global radial-Heisenberg metric in ReducedCurvature
and ReducedHessian. This file carries those results to the positive base,
and carries the genuine polar warped Ricci tensor to Cartesian coordinates.

The naturality results are reused from the pinned TauCeti dependency,
commit c7c4564a2d2b8569c6b0b754ab2de02515355909, The Tau Ceti
contributors, Apache-2.0. No curvature identity is introduced as an axiom.
-/

@[expose] public section

open Bundle Manifold VectorField TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Cartesian

noncomputable section

local instance transportSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (AngularAmbient p) = p + 1) := ⟨by simp [AngularAmbient]⟩

attribute [local instance] warpedBaseRiemannianBundle warpedPolarRiemannianBundle

local instance transportBaseSmooth (m : ℕ) :
    IsContMDiffRiemannianBundle (warpedBaseModel m) ∞ (ℝ × GroupCoordinates m)
      (fun a : WarpedBase m => TangentSpace (warpedBaseModel m) a) :=
  Bundle.instIsContMDiffRiemannianBundle (warpedBaseMetric m)

local instance transportBaseSmoothOne (m : ℕ) :
    IsContMDiffRiemannianBundle (warpedBaseModel m) 1 (ℝ × GroupCoordinates m)
      (fun a : WarpedBase m => TangentSpace (warpedBaseModel m) a) := by
  haveI := transportBaseSmooth m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local instance transportPolarSmooth (p m : ℕ) :
    IsContMDiffRiemannianBundle (warpedPolarModel p m) ∞
      ((ℝ × GroupCoordinates m) × EuclideanSpace ℝ (Fin p))
      (fun a : WarpedPolarDomain p m => TangentSpace (warpedPolarModel p m) a) :=
  Bundle.instIsContMDiffRiemannianBundle (warpedRiemannianMetric p m)

/-- Coefficients in the actual unnormalised radial-Heisenberg frame.
The central coefficient is the actual invariant one-form `dz-x·dy`. -/
def warpedBaseCoeff {m : ℕ} (a : WarpedBase m)
    (v : TangentSpace (warpedBaseModel m) a) : Reduced.Coeff m :=
  (v.1, v.2.1, v.2.2.1, heisTheta a.2 v.2)

@[simp] theorem warpedBaseToReduced_radial {m : ℕ} (a : WarpedBase m) :
    Reduced.radial (warpedBaseToReduced a) = (a.1 : ℝ) := rfl

theorem warpedBaseToReduced_mfderiv_eq_frame {m : ℕ} (a : WarpedBase m)
    (v : TangentSpace (warpedBaseModel m) a) :
    mfderiv (warpedBaseModel m) 𝓘(ℝ, Reduced.Space m) warpedBaseToReduced a v =
      Reduced.tangentFrame (warpedBaseToReduced a) (warpedBaseCoeff a v) := by
  change mvfderiv (warpedBaseModel m) warpedBaseToReduced a v =
    Reduced.rawFrame (warpedBaseToReduced a) (warpedBaseCoeff a v)
  rw [warpedBaseToReduced_mvfderiv, Reduced.rawFrame_apply]
  ext <;> simp [warpedBaseLinear, warpedBaseCoeff, heisTheta,
    warpedBaseToReduced, warpedBaseAmbient]

theorem warpedBaseMetric_eq_coeff {m : ℕ} (a : WarpedBase m)
    (v w : TangentSpace (warpedBaseModel m) a) :
    (warpedBaseMetric m).inner a v w =
      WarpedHeisenberg.metric (paperA a.1) (paperB a.1)
        (warpedBaseCoeff a v) (warpedBaseCoeff a w) := by
  rw [warpedBaseMetric_inner]
  simp only [WarpedHeisenberg.metric, WarpedHeisenberg.horizontal, warpedBaseCoeff,
    Finset.sum_add_distrib]
  ring

@[simp] theorem warpScalar_comp_warpedBaseToReduced (m : ℕ) :
    (@Reduced.warpScalar m) ∘ warpedBaseToReduced = @sphereWarp m := rfl

@[simp] theorem warpedPolarAmbientMap_radiusSquared {p m : ℕ} (a : WarpedPolarDomain p m) :
    radiusSquared (warpedPolarAmbientMap a) = (a.1.1 : ℝ) ^ 2 := by
  change radiusSquared (polarMap ((a.1.1 : ℝ),
    (spatialCoordinates p (a.2 : AngularAmbient p), a.1.2))) = _
  exact polarMap_radiusSquared _ _ (unitSphere_coordinates_unit a.2)

@[simp] theorem warpedPolarAmbientMap_baseU {p m : ℕ} (a : WarpedPolarDomain p m) :
    baseU (warpedPolarAmbientMap a) = paperU a.1.1 := by
  simp only [baseU, warpedPolarAmbientMap_radiusSquared, paperU]

@[simp] theorem warpedPolarAmbientMap_baseL {p m : ℕ} (a : WarpedPolarDomain p m) :
    baseL (warpedPolarAmbientMap a) = paperL a.1.1 := by
  simp only [baseL, warpedPolarAmbientMap_baseU, paperL]

section PositiveBase

attribute [local instance] Reduced.connectionRiemannianBundle

local instance transportReducedSmooth (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Reduced.Space m) ∞ (Reduced.Space m)
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ, Reduced.Space m) q) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric 0 m)

local instance transportReducedSmoothOne (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Reduced.Space m) 1 (Reduced.Space m)
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ, Reduced.Space m) q) := by
  haveI := transportReducedSmooth m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The full actual Ricci tensor on the positive base, for both source
Heisenberg groups and arbitrary tangent vectors, with every mixed entry. -/
theorem ricciTensor_warpedBase {m : ℕ} (hm : m = 1 ∨ m = 2) (a : WarpedBase m)
    (v w : TangentSpace (warpedBaseModel m) a) :
    (CovariantDerivative.leviCivitaConnection (warpedBaseModel m) (WarpedBase m)).ricciTensor
      a v w =
      WarpedHeisenberg.ricciForm
        (paperA a.1) (deriv paperA a.1) (deriv (deriv paperA) a.1)
        (paperB a.1) (deriv paperB a.1) (deriv (deriv paperB) a.1)
        (warpedBaseCoeff a v) (warpedBaseCoeff a w) := by
  rw [← (warpedBaseToReduced_isLocalRiemannianIsometry m).ricciTensor_mfderiv a v w,
    warpedBaseToReduced_mfderiv_eq_frame a v, warpedBaseToReduced_mfderiv_eq_frame a w]
  simpa only [warpedBaseToReduced_radial] using
    Reduced.ricciTensor_eq_ricciForm hm (warpedBaseToReduced a)
      (warpedBaseCoeff a v) (warpedBaseCoeff a w)

/-- The actual Hessian of the exact warping scalar on the positive base. -/
theorem hessian_sphereWarp {m : ℕ} (a : WarpedBase m)
    (v w : TangentSpace (warpedBaseModel m) a) :
    hessian (warpedBaseModel m) (@sphereWarp m) a v w =
      deriv (deriv paperF) a.1 * (warpedBaseCoeff a v).1 * (warpedBaseCoeff a w).1 +
        (paperA a.1 * deriv paperA a.1 * deriv paperF a.1) *
          WarpedHeisenberg.horizontal (warpedBaseCoeff a v) (warpedBaseCoeff a w) +
        (paperB a.1 * deriv paperB a.1 * deriv paperF a.1) *
          (warpedBaseCoeff a v).2.2.2 * (warpedBaseCoeff a w).2.2.2 := by
  have hu : ContMDiffAt 𝓘(ℝ, Reduced.Space m) 𝓘(ℝ) 2 Reduced.warpScalar
      (warpedBaseToReduced a) := (Reduced.contMDiff_warpScalar m _).of_le (by simp)
  have hh := (warpedBaseToReduced_isLocalRiemannianIsometry m).hessian_comp hu v w
  simpa only [warpScalar_comp_warpedBaseToReduced, warpedBaseToReduced_mfderiv_eq_frame,
    Reduced.hessian_warpScalar, warpedBaseToReduced_radial] using hh

theorem laplaceBeltrami_sphereWarp {m : ℕ} (a : WarpedBase m) :
    laplaceBeltrami (warpedBaseModel m) (@sphereWarp m) a =
      deriv (deriv paperF) a.1 +
        2 * (m : ℝ) * (deriv paperA a.1 / paperA a.1) * deriv paperF a.1 +
        (deriv paperB a.1 / paperB a.1) * deriv paperF a.1 := by
  have hu : ContMDiffAt 𝓘(ℝ, Reduced.Space m) 𝓘(ℝ) 2 Reduced.warpScalar
      (warpedBaseToReduced a) := (Reduced.contMDiff_warpScalar m _).of_le (by simp)
  have hh := (warpedBaseToReduced_isLocalRiemannianIsometry m).laplaceBeltrami_comp hu
  simpa only [warpScalar_comp_warpedBaseToReduced, Reduced.laplaceBeltrami_warpScalar,
    warpedBaseToReduced_radial] using hh

theorem norm_sq_mgradient_sphereWarp {m : ℕ} (a : WarpedBase m) :
    ‖mgradient (warpedBaseModel m) (@sphereWarp m) a‖ ^ 2 = (deriv paperF a.1) ^ 2 := by
  have hu : MDifferentiableAt 𝓘(ℝ, Reduced.Space m) 𝓘(ℝ) Reduced.warpScalar
      (warpedBaseToReduced a) :=
    (Reduced.contMDiff_warpScalar m).mdifferentiableAt (by simp)
  have hh := (warpedBaseToReduced_isLocalRiemannianIsometry m).norm_mgradient_comp hu
  rw [warpScalar_comp_warpedBaseToReduced] at hh
  rw [hh, Reduced.norm_sq_mgradient_warpScalar, warpedBaseToReduced_radial]

end PositiveBase

/-- Ricci transport stated directly for the two actual smooth metric objects,
so the Cartesian conclusion does not depend on an ambient default metric. -/
theorem ricciTensor_warpedPolar_to_Cartesian {p m : ℕ} (a : WarpedPolarDomain p m)
    (v w : TangentSpace (warpedPolarModel p m) a) :
    (riemannianMetric p m).ricciTensor (warpedPolarAmbientMap a)
      (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a v)
      (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a w) =
      (warpedRiemannianMetric p m).ricciTensor a v w := by
  have h : (warpedPolarPullbackMetric p m).ricciTensor a v w =
      (riemannianMetric p m).ricciTensor (warpedPolarAmbientMap a)
        (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a v)
        (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a w) := by
    rw [(warpedPolarPullbackMetric p m).ricciTensor_def a,
      (riemannianMetric p m).ricciTensor_def (warpedPolarAmbientMap a)]
    exact (riemannianMetric p m).ricciTensor_pullback_of_isInvertible
      (by simpa using warpedPolarAmbientMap_contMDiff p m)
      warpedPolarAmbientMap_isInvertible a v w
  rw [warpedPolarPullbackMetric_eq] at h
  exact h.symm

#print axioms warpedBaseToReduced_mfderiv_eq_frame
#print axioms ricciTensor_warpedBase
#print axioms hessian_sphereWarp
#print axioms laplaceBeltrami_sphereWarp
#print axioms norm_sq_mgradient_sphereWarp
#print axioms ricciTensor_warpedPolar_to_Cartesian

end
end RicciVerification.Cartesian
