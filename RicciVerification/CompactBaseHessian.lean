module

public import RicciVerification.CompactBaseGeometry
public import RicciVerification.VariableBergerHessian
public import RicciVerification.MetricScalarTransport
import Mathlib.Tactic.Ring

/-! Actual scalar suppliers for the compact positive-meridian base.
The already checked radial Hessian is transported by the genuine local
Riemannian isometry from the exact paper base metric. All operators here
are explicitly attached to that metric object. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] hopfDimension

def globalSphereWarp (S r : ℝ) : ℝ := paperF (meridianRadius S r)

theorem globalSphereWarp_contDiff (S : ℝ) : ContDiff ℝ ∞ (globalSphereWarp S) :=
  Cartesian.paperF_contDiff.comp (meridianRadius_contDiff S)

theorem globalSphereWarp_comp_baseInclusion {S : ℝ} {m : ℕ} :
    (fun q : VariableBerger.Space m => globalSphereWarp S q.1) ∘ (@baseInclusion S m) =
      sphereWarp := rfl

section ScalarSuppliers
variable {S : ℝ} {m : ℕ} (hS : 0 < S)

theorem metricHessian_sphereWarp (a : OpenBase S m)
    (v w : TangentSpace (openBaseModel m) a) :
    Berger.metricHessian (baseMetric S m hS) sphereWarp a v w =
      deriv (deriv (globalSphereWarp S)) a.1 * v.1 * w.1 +
      deriv (globalSphereWarp S) a.1 *
        ((deriv (globalHorizontalWeight S) a.1 / 2) * hopfHorizontalForm a.2 v.2 w.2 +
          (deriv (globalVerticalWeight S) a.1 / 2) *
            (hopfOneForm a.2 v.2 * hopfOneForm a.2 w.2)) := by
  have hu : ContMDiffAt (VariableBerger.model m) 𝓘(ℝ, ℝ) 2
      (fun q : VariableBerger.Space m => globalSphereWarp S q.1) (baseInclusion a) :=
    ((globalSphereWarp_contDiff S).contMDiff.comp contMDiff_fst (baseInclusion a)).of_le (by simp)
  have hh := Berger.metricHessian_comp (baseMetric S m hS) (globalBaseMetric S m hS)
    (baseInclusion_isLocalRiemannianIsometry S m hS) hu v w
  rw [globalSphereWarp_comp_baseInclusion, baseInclusion_mfderiv, baseInclusion_mfderiv] at hh
  rw [hh]
  change Berger.metricHessian
    (VariableBerger.riemannianMetric m (globalHorizontalWeight S) (globalVerticalWeight S)
      (globalHorizontalWeight_contDiff S) (globalVerticalWeight_contDiff S)
      (globalHorizontalWeight_pos hS) (globalVerticalWeight_pos hS))
    (fun q : VariableBerger.Space m => globalSphereWarp S q.1) (baseInclusion a) v w = _
  rw [VariableBerger.metricHessian_radial_function _ _ _ _ _ _
    (globalSphereWarp S) (globalSphereWarp_contDiff S)]
  simp only [VariableBerger.referenceForm_apply, VariableBerger.eta_apply,
    baseInclusion, Hopf.eta_eq_compact, Hopf.roundForm_apply,
    hopfHorizontalForm, Hopf.inclusionTangent, hopfInclusionTangent]
  ring

theorem metricLaplacian_sphereWarp (a : OpenBase S m) :
    Berger.metricLaplacian (baseMetric S m hS) sphereWarp a =
      deriv (deriv (globalSphereWarp S)) a.1 +
        (2 * (m : ℝ) * (deriv (globalHorizontalWeight S) a.1 /
          (2 * globalHorizontalWeight S a.1)) +
          deriv (globalVerticalWeight S) a.1 / (2 * globalVerticalWeight S a.1)) *
            deriv (globalSphereWarp S) a.1 := by
  have hu : ContMDiffAt (VariableBerger.model m) 𝓘(ℝ, ℝ) 2
      (fun q : VariableBerger.Space m => globalSphereWarp S q.1) (baseInclusion a) :=
    ((globalSphereWarp_contDiff S).contMDiff.comp contMDiff_fst (baseInclusion a)).of_le (by simp)
  have hh := Berger.metricLaplacian_comp (baseMetric S m hS) (globalBaseMetric S m hS)
    (baseInclusion_isLocalRiemannianIsometry S m hS) hu
  rw [globalSphereWarp_comp_baseInclusion] at hh
  rw [hh]
  exact VariableBerger.metricLaplacian_radial_function
    (globalHorizontalWeight S) (globalVerticalWeight S)
    (globalHorizontalWeight_contDiff S) (globalVerticalWeight_contDiff S)
    (globalHorizontalWeight_pos hS) (globalVerticalWeight_pos hS)
    (globalSphereWarp S) (globalSphereWarp_contDiff S) (baseInclusion a)

theorem metricGradientNormSq_sphereWarp (a : OpenBase S m) :
    Berger.metricGradientNormSq (baseMetric S m hS) sphereWarp a =
      (deriv (globalSphereWarp S) a.1) ^ 2 := by
  have hu : MDifferentiableAt (VariableBerger.model m) 𝓘(ℝ, ℝ)
      (fun q : VariableBerger.Space m => globalSphereWarp S q.1) (baseInclusion a) :=
    ((globalSphereWarp_contDiff S).contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)
  have hh := Berger.metricGradientNormSq_comp (baseMetric S m hS) (globalBaseMetric S m hS)
    (baseInclusion_isLocalRiemannianIsometry S m hS) hu
  rw [globalSphereWarp_comp_baseInclusion] at hh
  rw [hh]
  exact VariableBerger.metricGradientNormSq_radial_function
    (globalHorizontalWeight S) (globalVerticalWeight S)
    (globalHorizontalWeight_contDiff S) (globalVerticalWeight_contDiff S)
    (globalHorizontalWeight_pos hS) (globalVerticalWeight_pos hS)
    (globalSphereWarp S) (baseInclusion a)

end ScalarSuppliers
end
end RicciVerification.Compact
