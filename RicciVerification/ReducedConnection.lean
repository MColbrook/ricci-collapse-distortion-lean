module

public import RicciVerification.ReducedFrame
public import RicciVerification.HeisenbergConnection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
The actual Levi-Civita connection of the constructed radial--Heisenberg
base metric. Coefficients in the unnormalised frame are transported by
an explicit invertible shear into the tangent bundle of the Cartesian
space. No connection or curvature formula is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Bundle Manifold VectorField
open scoped BigOperators ContDiff Manifold

namespace RicciVerification.Reduced

noncomputable section

abbrev Coeff (m : ℕ) := WarpedHeisenberg.Coeff m

def coefficientEquiv (m : ℕ) : Coeff m ≃ₗ[ℝ] Space m where
  toFun u := (fun _ ↦ u.1, u.2.1, u.2.2.1, u.2.2.2)
  invFun v := (v.1 0, v.2.1, v.2.2.1, v.2.2.2)
  left_inv u := rfl
  right_inv v := by
    ext i
    · have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      rfl
    · rfl
    · rfl
    · rfl
  map_add' u v := rfl
  map_smul' c u := rfl

def rawFrame {m : ℕ} (q : Space m) : Coeff m ≃ₗ[ℝ] Space m :=
  (coefficientEquiv m).trans (frameEquiv q)

@[simp] theorem rawFrame_apply {m : ℕ} (q : Space m) (u : Coeff m) :
    rawFrame q u = (fun _ ↦ u.1, u.2.1, u.2.2.1,
      u.2.2.2 + ∑ i, q.2.1 i * u.2.2.1 i) := rfl

def tangentFrame {m : ℕ} (q : Space m) :
    Coeff m ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Space m) q :=
  (rawFrame q).trans
    (tangentSpaceCastModel 𝓘(ℝ, Space m) q).symm.toLinearEquiv

def frameDerivative {m : ℕ} (u : Coeff m) : Space m →L[ℝ] Space m :=
  ∑ i, u.2.2.1 i • YLinear i

@[simp] theorem frameDerivative_apply {m : ℕ} (u : Coeff m) (q : Space m) :
    frameDerivative u q = (0, 0, 0, ∑ i, q.2.1 i * u.2.2.1 i) := by
  ext <;> simp [frameDerivative, Prod.fst_sum, Prod.snd_sum, mul_comm]

theorem rawFrame_eq_affine {m : ℕ} (u : Coeff m) (q : Space m) :
    rawFrame q u = frameDerivative u q + coefficientEquiv m u := by
  ext <;> simp [coefficientEquiv, add_comm]

theorem hasFDerivAt_rawFrame {m : ℕ} (u : Coeff m) (q : Space m) :
    HasFDerivAt (fun p ↦ rawFrame p u) (frameDerivative u) q := by
  convert (frameDerivative u).hasFDerivAt.add_const (coefficientEquiv m u) using 1
  funext p
  exact rawFrame_eq_affine u p

theorem contDiff_rawFrame {m : ℕ} (u : Coeff m) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : Space m ↦ rawFrame p u) := by
  have heq : (fun p : Space m ↦ rawFrame p u) =
      fun p ↦ frameDerivative u p + coefficientEquiv m u :=
    funext (rawFrame_eq_affine u)
  rw [heq]
  exact (frameDerivative u).contDiff.add contDiff_const

theorem mdifferentiableAt_tangentFrame {m : ℕ} (u : Coeff m) (q : Space m) :
    MDifferentiableAt 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent
      (fun p ↦ (⟨p, tangentFrame p u⟩ : TangentBundle 𝓘(ℝ, Space m) (Space m))) q := by
  have h : ContMDiff 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent ∞
      (fun p ↦ (⟨p, tangentFrame p u⟩ : TangentBundle 𝓘(ℝ, Space m) (Space m))) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_rawFrame u ∞
  exact (h q).mdifferentiableAt (by simp)

theorem lieBracket_rawFrame {m : ℕ} (u v : Coeff m) (q : Space m) :
    VectorField.lieBracket ℝ (fun p ↦ rawFrame p u) (fun p ↦ rawFrame p v) q =
      rawFrame q (WarpedHeisenberg.bracket u v) := by
  rw [VectorField.lieBracket, (hasFDerivAt_rawFrame v q).fderiv,
    (hasFDerivAt_rawFrame u q).fderiv]
  ext <;> simp [WarpedHeisenberg.bracket, WarpedHeisenberg.omega,
    Finset.sum_sub_distrib, mul_comm]

theorem mlieBracket_tangentFrame {m : ℕ} (u v : Coeff m) (q : Space m) :
    mlieBracket 𝓘(ℝ, Space m) (fun p ↦ tangentFrame p u) (fun p ↦ tangentFrame p v) q =
      tangentFrame q (WarpedHeisenberg.bracket u v) := by
  change mlieBracket 𝓘(ℝ, Space m) (fun p ↦ rawFrame p u) (fun p ↦ rawFrame p v) q =
    rawFrame q (WarpedHeisenberg.bracket u v)
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ]
  exact lieBracket_rawFrame u v q

/-- This named bundle instance installs exactly the already constructed
Cartesian metric, with no change to its tensor. -/
@[instance_reducible] def connectionRiemannianBundle (m : ℕ) :
    RiemannianBundle (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) :=
  ⟨(Cartesian.riemannianMetric 0 m).toRiemannianMetric⟩

attribute [local instance] connectionRiemannianBundle

local instance connectionSmooth (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) :=
  Bundle.instIsContMDiffRiemannianBundle (Cartesian.riemannianMetric 0 m)

local instance connectionSmoothOne (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) 1 (Space m)
      (fun q : Space m ↦ TangentSpace 𝓘(ℝ, Space m) q) := by
  haveI := connectionSmooth m
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

theorem inner_tangentFrame {m : ℕ} (q : Space m) (u v : Coeff m) :
    inner ℝ (tangentFrame q u) (tangentFrame q v) =
      WarpedHeisenberg.metric (paperA (radial q)) (paperB (radial q)) u v := by
  change (Cartesian.riemannianMetric 0 m).inner q (tangentFrame q u) (tangentFrame q v) = _
  rw [Cartesian.riemannianMetric_inner]
  change Cartesian.metricTensor q (rawFrame q u) (rawFrame q v) = _
  rw [metricTensor_apply]
  simp [WarpedHeisenberg.metric, WarpedHeisenberg.horizontal, radial, heisTheta,
    Finset.sum_add_distrib, mul_add]
  ring

def radialLinear (m : ℕ) : Space m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (HeisenbergCoordinates m))

@[simp] theorem radialLinear_apply {m : ℕ} (q : Space m) :
    radialLinear m q = radial q := rfl

theorem frame_metric_hasFDerivAt {m : ℕ} (q : Space m) (u v : Coeff m) :
    HasFDerivAt
      (fun p : Space m ↦ inner ℝ (tangentFrame p u) (tangentFrame p v))
      ((2 * paperA (radial q) * deriv paperA (radial q) * WarpedHeisenberg.horizontal u v +
        2 * paperB (radial q) * deriv paperB (radial q) * u.2.2.2 * v.2.2.2) •
          radialLinear m) q := by
  have hrad : HasFDerivAt (@radial m) (radialLinear m) q :=
    (radialLinear m).hasFDerivAt
  have hA := (paperA_hasDerivAt (radial q)).comp_hasFDerivAt q hrad
  have hB := (paperB_hasDerivAt (radial q)).comp_hasFDerivAt q hrad
  rw [← (paperA_hasDerivAt (radial q)).deriv] at hA
  rw [← (paperB_hasDerivAt (radial q)).deriv] at hB
  have h := (hasFDerivAt_const (u.1 * v.1) q).add
    (((hA.pow 2).mul_const (WarpedHeisenberg.horizontal u v)).add
      (((hB.pow 2).mul_const u.2.2.2).mul_const v.2.2.2))
  convert h using 1
  · funext p
    rw [inner_tangentFrame]
    unfold WarpedHeisenberg.metric
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply, add_apply, zero_add, Function.comp_apply,
      Nat.reduceSub, pow_one, smul_eq_mul]
    ring

theorem mvfderiv_inner_tangentFrame {m : ℕ} (q : Space m) (u v w : Coeff m) :
    mvfderiv 𝓘(ℝ, Space m)
      (fun p ↦ inner ℝ (tangentFrame p u) (tangentFrame p v)) q (tangentFrame q w) =
      WarpedHeisenberg.metricDerivative (paperA (radial q)) (deriv paperA (radial q))
        (paperB (radial q)) (deriv paperB (radial q)) w u v := by
  rw [mvfderiv_eq_fderiv, (frame_metric_hasFDerivAt q u v).fderiv]
  change
    (2 * paperA (radial q) * deriv paperA (radial q) * WarpedHeisenberg.horizontal u v +
      2 * paperB (radial q) * deriv paperB (radial q) * u.2.2.2 * v.2.2.2) *
      radial (rawFrame q w) = _
  simp only [rawFrame_apply, radial, WarpedHeisenberg.metricDerivative]
  ring

/-- The coefficients below are the actual Levi-Civita connection of the
paper's constructed radial--Heisenberg base metric, for every `m`. -/
theorem leviCivitaConnection_tangentFrame {m : ℕ} (q : Space m) (u v : Coeff m) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Space m) (Space m)
      (fun p ↦ tangentFrame p v) q (tangentFrame q u) =
      tangentFrame q
        (WarpedHeisenberg.gamma (paperA (radial q)) (deriv paperA (radial q))
          (paperB (radial q)) (deriv paperB (radial q)) u v) := by
  exact WarpedHeisenberg.leviCivitaConnection_frame tangentFrame
    (paperA ∘ radial) ((deriv paperA) ∘ radial) (paperB ∘ radial) ((deriv paperB) ∘ radial) q
    (fun c ↦ mdifferentiableAt_tangentFrame c q) inner_tangentFrame
    (fun c d e ↦ mvfderiv_inner_tangentFrame q c d e)
    (fun c d ↦ mlieBracket_tangentFrame c d q)
    (paperA_pos (radial q)).ne' (paperB_pos (radial q)).ne' u v

#print axioms leviCivitaConnection_tangentFrame

end
end RicciVerification.Reduced
