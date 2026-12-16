module

public import RicciVerification.ReducedCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual gradient, Hessian and Laplace--Beltrami operator of the sphere
warping function on the constructed radial--Heisenberg base. The gradient,
Hessian and divergence/trace definitions are reused from the pinned Tau
Ceti development, Apache-2.0, The Tau Ceti contributors. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Bundle Manifold VectorField
open scoped BigOperators ContDiff Manifold

namespace RicciVerification.Reduced

noncomputable section

attribute [local instance] connectionRiemannianBundle

local instance hessianMetricSmooth (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) :=
  Bundle.instIsContMDiffRiemannianBundle (Cartesian.riemannianMetric 0 m)

local instance hessianMetricSmoothOne (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) 1 (Space m)
      (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) := by
  haveI := hessianMetricSmooth m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

def warpScalar {m : ℕ} (q : Space m) : ℝ := paperF (radial q)

def warpGradient (m : ℕ) (r : ℝ) : Coeff m := (deriv paperF r, 0, 0, 0)

theorem contDiff_warpScalar (m : ℕ) : ContDiff ℝ ∞ (@warpScalar m) := by
  have hU : ContDiff ℝ ∞ (fun q : Space m ↦ paperU (radial q)) := by
    simp only [paperU]
    exact contDiff_const.add ((radialLinear m).contDiff.pow 2)
  change ContDiff ℝ ∞
    (fun q : Space m ↦ radial q * paperU (radial q) ^ (-(1 : ℝ) / 4))
  exact (radialLinear m).contDiff.mul (hU.rpow_const_of_ne fun q ↦ (paperU_pos (radial q)).ne')

theorem contMDiff_warpScalar (m : ℕ) :
    ContMDiff 𝓘(ℝ, Space m) 𝓘(ℝ) ∞ (@warpScalar m) :=
  (contDiff_warpScalar m).contMDiff

theorem hasFDerivAt_warpScalar {m : ℕ} (q : Space m) :
    HasFDerivAt (@warpScalar m) ((deriv paperF (radial q)) • radialLinear m) q := by
  exact (paperF_hasDerivAt (radial q)).differentiableAt.hasDerivAt.comp_hasFDerivAt q
    (radialLinear m).hasFDerivAt

theorem mvfderiv_warpScalar {m : ℕ} (q : Space m) (u : Coeff m) :
    mvfderiv 𝓘(ℝ, Space m) (@warpScalar m) q (tangentFrame q u) =
      deriv paperF (radial q) * u.1 := by
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_warpScalar q).fderiv]
  rfl

theorem mgradient_warpScalar {m : ℕ} (q : Space m) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, Space m) (@warpScalar m) q =
      tangentFrame q (warpGradient m (radial q)) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨u, rfl⟩ := (tangentFrame q).surjective z
  rw [TauCeti.Manifold.inner_mgradient, mvfderiv_warpScalar, inner_tangentFrame]
  simp [WarpedHeisenberg.metric, WarpedHeisenberg.horizontal, warpGradient]

theorem norm_sq_mgradient_warpScalar {m : ℕ} (q : Space m) :
    ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Space m) (@warpScalar m) q‖ ^ 2 =
      (deriv paperF (radial q)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mgradient_warpScalar, inner_tangentFrame]
  simp [WarpedHeisenberg.metric, WarpedHeisenberg.horizontal, warpGradient, pow_two]

theorem hasDerivAt_warpGradient (m : ℕ) (r : ℝ) :
    HasDerivAt (warpGradient m) (deriv (deriv paperF) r, 0, 0, 0) r := by
  exact (paperF_deriv_hasDerivAt r).differentiableAt.hasDerivAt.prodMk
    ((hasDerivAt_const r (0 : Fin m → ℝ)).prodMk
      ((hasDerivAt_const r (0 : Fin m → ℝ)).prodMk (hasDerivAt_const r (0 : ℝ))))

def warpHessianEnd {m : ℕ} (r : ℝ) (u : Coeff m) : Coeff m :=
  (deriv (deriv paperF) r * u.1,
    fun i ↦ (deriv paperA r / paperA r * deriv paperF r) * u.2.1 i,
    fun i ↦ (deriv paperA r / paperA r * deriv paperF r) * u.2.2.1 i,
    (deriv paperB r / paperB r * deriv paperF r) * u.2.2.2)

theorem leviCivitaConnection_mgradient_warpScalar {m : ℕ} (q : Space m) (u : Coeff m) :
    baseConnection m (TauCeti.Manifold.mgradient 𝓘(ℝ, Space m) (@warpScalar m)) q
      (tangentFrame q u) = tangentFrame q (warpHessianEnd (radial q) u) := by
  have hg : TauCeti.Manifold.mgradient 𝓘(ℝ, Space m) (@warpScalar m) =
      radialFrameSection (warpGradient m) := funext mgradient_warpScalar
  rw [hg, leviCivitaConnection_radialFrameSection q (hasDerivAt_warpGradient m (radial q)) u]
  congr 1
  ext <;> simp [WarpedHeisenberg.gamma, WarpedHeisenberg.horizontal,
    WarpedHeisenberg.omega, warpGradient, warpHessianEnd] <;> ring

theorem horizontal_warpHessianEnd {m : ℕ} (r : ℝ) (u v : Coeff m) :
    WarpedHeisenberg.horizontal (warpHessianEnd r u) v =
      (deriv paperA r / paperA r * deriv paperF r) * WarpedHeisenberg.horizontal u v := by
  unfold WarpedHeisenberg.horizontal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [warpHessianEnd]
  ring

/-- Full actual Hessian, with every mixed entry included. -/
theorem hessian_warpScalar {m : ℕ} (q : Space m) (u v : Coeff m) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Space m) (@warpScalar m) q
      (tangentFrame q u) (tangentFrame q v) =
      deriv (deriv paperF) (radial q) * u.1 * v.1 +
        (paperA (radial q) * deriv paperA (radial q) * deriv paperF (radial q)) *
          WarpedHeisenberg.horizontal u v +
        (paperB (radial q) * deriv paperB (radial q) * deriv paperF (radial q)) *
          u.2.2.2 * v.2.2.2 := by
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient,
    leviCivitaConnection_mgradient_warpScalar, inner_tangentFrame]
  unfold WarpedHeisenberg.metric
  rw [horizontal_warpHessianEnd]
  dsimp [warpHessianEnd]
  field_simp [(paperA_pos (radial q)).ne', (paperB_pos (radial q)).ne']

theorem trace_warpHessianEnd (m : ℕ) (r : ℝ) :
    (∑ i, (WarpedHeisenberg.coefficientBasis m).repr
      (warpHessianEnd r (WarpedHeisenberg.coefficientBasis m i)) i) =
      deriv (deriv paperF) r + 2 * (m : ℝ) * (deriv paperA r / paperA r) * deriv paperF r +
        (deriv paperB r / paperB r) * deriv paperF r := by
  classical
  simp [WarpedHeisenberg.coefficientBasis, warpHessianEnd, Fintype.sum_sum_type,
    Pi.single_apply, nsmul_eq_mul]
  ring

private theorem trace_eq_sum_basis {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι] (b : Module.Basis ι R V) (L : V →ₗ[R] V) :
    LinearMap.trace R V L = ∑ i, b.repr (L (b i)) i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem laplaceBeltrami_warpScalar {m : ℕ} (q : Space m) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Space m) (@warpScalar m) q =
      deriv (deriv paperF) (radial q) +
        2 * (m : ℝ) * (deriv paperA (radial q) / paperA (radial q)) * deriv paperF (radial q) +
        (deriv paperB (radial q) / paperB (radial q)) * deriv paperF (radial q) := by
  have hLC (u : Coeff m) :
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Space m) (Space m)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Space m) (@warpScalar m)) q (tangentFrame q u) =
          tangentFrame q (warpHessianEnd (radial q) u) :=
    leviCivitaConnection_mgradient_warpScalar q u
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def,
    trace_eq_sum_basis (tangentBasis q)]
  simpa only [tangentBasis, Module.Basis.map_apply,
    ContinuousLinearMap.coe_coe, hLC, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
      trace_warpHessianEnd m (radial q)

#print axioms mgradient_warpScalar
#print axioms contMDiff_warpScalar
#print axioms norm_sq_mgradient_warpScalar
#print axioms hessian_warpScalar
#print axioms laplaceBeltrami_warpScalar

end
end RicciVerification.Reduced
