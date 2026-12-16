/-
The adapted coercive Riemannian-metric constructor and tangent trivialization helper:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import RicciVerification.Warps
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

/-!
# The actual Cartesian metric tensor of the paper

The tangent-vector pairing below is the paper's tensor, expressed in the
global Cartesian coordinates on `R^(p+1) × R^m × R^m × R`.  In particular,
the central one-form is `dz - x · dy`; it has not been replaced by `dz`.
The spherical coefficient at the polar axis is rationalized rather than
defined by a quotient that vanishes in both numerator and denominator.

This file does not define a Ricci tensor, assert completeness, or identify
the previously checked polynomials with curvature.  Its intended scope is
the construction, symmetry, positivity and smoothness of the actual metric.

The continuous-bilinear-map and smoothness infrastructure is reused from
Mathlib (Apache-2.0), particularly its Riemannian bundle constructions by
Sébastien Gouëzel and its finite-dimensional smoothness lemmas by
Sébastien Gouëzel and Floris van Doorn.
-/

@[expose] public section

open scoped BigOperators ContDiff

set_option synthInstance.maxHeartbeats 200000

namespace RicciVerification.Cartesian

noncomputable section

@[simp] theorem du_apply {p m : ℕ} (i : Fin (p + 1)) (v : Space p m) :
    du p m i v = v.1 i := rfl

@[simp] theorem dx_apply {p m : ℕ} (i : Fin m) (v : Space p m) :
    dx p m i v = v.2.1 i := rfl

@[simp] theorem dy_apply {p m : ℕ} (i : Fin m) (v : Space p m) :
    dy p m i v = v.2.2.1 i := rfl

@[simp] theorem dz_apply {p m : ℕ} (v : Space p m) :
    dz p m v = v.2.2.2 := rfl

@[simp] theorem squareCovector_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) (v w : E) :
    squareCovector l v w = l v * l w := rfl

theorem metricTensor_apply {p m : ℕ} (q v w : Space p m) :
    metricTensor q v w =
      sphericalWeight q * (∑ i, v.1 i * w.1 i) +
      axisCorrection q * ((∑ i, q.1 i * v.1 i) * (∑ i, q.1 i * w.1 i)) +
      (horizontalWeight q) ^ 2 *
        ((∑ i, v.2.1 i * w.2.1 i) + ∑ i, v.2.2.1 i * w.2.2.1 i) +
      (centralWeight q) ^ 2 *
        ((v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) *
         (w.2.2.2 - ∑ i, q.2.1 i * w.2.2.1 i)) := by
  simp [metricTensor, radialCovector, centralCovector]
  ring

theorem metricTensor_symmetric {p m : ℕ} (q v w : Space p m) :
    metricTensor q v w = metricTensor q w v := by
  simp only [metricTensor_apply]
  simp only [mul_comm]

theorem radiusSquared_nonneg {p m : ℕ} (q : Space p m) : 0 ≤ radiusSquared q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem baseU_pos {p m : ℕ} (q : Space p m) : 0 < baseU q := by
  dsimp [baseU]
  linarith [radiusSquared_nonneg q]

theorem baseL_ge_hundred {p m : ℕ} (q : Space p m) : 100 ≤ baseL q := by
  have : 1 ≤ baseU q := by dsimp [baseU]; linarith [radiusSquared_nonneg q]
  dsimp [baseL]
  linarith [Real.log_nonneg this]

theorem baseL_pos {p m : ℕ} (q : Space p m) : 0 < baseL q := by
  linarith [baseL_ge_hundred q]

theorem sphericalWeight_pos {p m : ℕ} (q : Space p m) : 0 < sphericalWeight q :=
  Real.rpow_pos_of_pos (baseU_pos q) _

theorem axisCorrection_pos {p m : ℕ} (q : Space p m) : 0 < axisCorrection q := by
  dsimp [axisCorrection]
  have hs : 0 < Real.sqrt (baseU q) := Real.sqrt_pos.2 (baseU_pos q)
  positivity

theorem horizontalWeight_pos {p m : ℕ} (q : Space p m) : 0 < horizontalWeight q :=
  Real.rpow_pos_of_pos (baseL_pos q) _

theorem centralWeight_pos {p m : ℕ} (q : Space p m) : 0 < centralWeight q := by
  dsimp [centralWeight]
  exact mul_pos (by norm_num) (mul_pos
    (Real.rpow_pos_of_pos (baseU_pos q) _) (Real.rpow_pos_of_pos (baseL_pos q) _))

theorem metricTensor_nonneg {p m : ℕ} (q v : Space p m) :
    0 ≤ metricTensor q v v := by
  rw [metricTensor_apply]
  have hU : 0 ≤ ∑ i, v.1 i * v.1 i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hX : 0 ≤ ∑ i, v.2.1 i * v.2.1 i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hY : 0 ≤ ∑ i, v.2.2.1 i * v.2.2.1 i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (sphericalWeight_pos q).le hU)
    (mul_nonneg (axisCorrection_pos q).le (mul_self_nonneg _)))
    (mul_nonneg (sq_nonneg _) (add_nonneg hX hY)))
    (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

theorem metricTensor_positive {p m : ℕ} (q v : Space p m) (hv : v ≠ 0) :
    0 < metricTensor q v v := by
  have hnn := metricTensor_nonneg q v
  apply lt_of_le_of_ne hnn
  intro hz
  apply hv
  have hzero : metricTensor q v v = 0 := hz.symm
  rw [metricTensor_apply] at hzero
  have hD := sphericalWeight_pos q
  have hK := axisCorrection_pos q
  have hA := horizontalWeight_pos q
  have hB := centralWeight_pos q
  have hU : 0 ≤ ∑ i, v.1 i * v.1 i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hX : 0 ≤ ∑ i, v.2.1 i * v.2.1 i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hY : 0 ≤ ∑ i, v.2.2.1 i * v.2.2.1 i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hrad := mul_nonneg hK.le (mul_self_nonneg (∑ i, q.1 i * v.1 i))
  have hhor := mul_nonneg (sq_nonneg (horizontalWeight q)) (add_nonneg hX hY)
  have hcen := mul_nonneg (sq_nonneg (centralWeight q))
    (mul_self_nonneg (v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i))
  have hu0 : (∑ i, v.1 i * v.1 i) = 0 := by nlinarith
  have hxy0 : (∑ i, v.2.1 i * v.2.1 i) + (∑ i, v.2.2.1 i * v.2.2.1 i) = 0 := by
    nlinarith [mul_pos hA hA, mul_nonneg hD.le hU]
  have hx0 : (∑ i, v.2.1 i * v.2.1 i) = 0 := by linarith
  have hy0 : (∑ i, v.2.2.1 i * v.2.2.1 i) = 0 := by linarith
  have hu : v.1 = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (v.1 j))).mp hu0 i (Finset.mem_univ i)
    simpa using (mul_self_eq_zero.mp this)
  have hx : v.2.1 = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (v.2.1 j))).mp hx0 i (Finset.mem_univ i)
    simpa using (mul_self_eq_zero.mp this)
  have hy : v.2.2.1 = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (v.2.2.1 j))).mp hy0 i (Finset.mem_univ i)
    simpa using (mul_self_eq_zero.mp this)
  have hz0 : v.2.2.2 = 0 := by
    simp only [hu, hx, hy, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
      add_zero, zero_add] at hzero
    exact mul_self_eq_zero.mp
      ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hB.ne'))
  exact Prod.ext hu (Prod.ext hx (Prod.ext hy hz0))

theorem radiusSquared_contDiff (p m : ℕ) :
    ContDiff ℝ ∞ (@radiusSquared p m) := by
  unfold radiusSquared
  fun_prop

theorem baseU_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@baseU p m) :=
  contDiff_const.add (radiusSquared_contDiff p m)

theorem baseL_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@baseL p m) :=
  contDiff_const.add ((baseU_contDiff p m).log fun q => (baseU_pos q).ne')

theorem sphericalWeight_contDiff (p m : ℕ) :
    ContDiff ℝ ∞ (@sphericalWeight p m) :=
  (baseU_contDiff p m).rpow_const_of_ne fun q => (baseU_pos q).ne'

theorem axisCorrection_contDiff (p m : ℕ) :
    ContDiff ℝ ∞ (@axisCorrection p m) := by
  have hs := (baseU_contDiff p m).sqrt fun q => (baseU_pos q).ne'
  exact contDiff_const.div (hs.mul (contDiff_const.add hs)) fun q => by
    have hh := Real.sqrt_pos.2 (baseU_pos q)
    positivity

theorem horizontalWeight_contDiff (p m : ℕ) :
    ContDiff ℝ ∞ (@horizontalWeight p m) :=
  (baseL_contDiff p m).rpow_const_of_ne fun q => (baseL_pos q).ne'

theorem centralWeight_contDiff (p m : ℕ) :
    ContDiff ℝ ∞ (@centralWeight p m) :=
  contDiff_const.mul (((baseU_contDiff p m).rpow_const_of_ne
    (fun q => (baseU_pos q).ne')).mul
    ((baseL_contDiff p m).rpow_const_of_ne fun q => (baseL_pos q).ne'))

/-- Smoothness of the continuous bilinear tensor on the whole Cartesian space,
including `u=0`; no differentiability of `|u|` at zero is used. -/
theorem metricTensor_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@metricTensor p m) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [metricTensor_apply]
  have hD := sphericalWeight_contDiff p m
  have hK := axisCorrection_contDiff p m
  have hA := horizontalWeight_contDiff p m
  have hB := centralWeight_contDiff p m
  fun_prop

theorem baseU_eq_paperU_radius {p m : ℕ} (q : Space p m) :
    baseU q = paperU (Real.sqrt (radiusSquared q)) := by
  simp only [baseU, paperU, Real.sq_sqrt (radiusSquared_nonneg q)]

theorem baseL_eq_paperL_radius {p m : ℕ} (q : Space p m) :
    baseL q = paperL (Real.sqrt (radiusSquared q)) := by
  simp only [baseL, paperL, baseU_eq_paperU_radius]

theorem horizontalWeight_eq_paperA {p m : ℕ} (q : Space p m) :
    horizontalWeight q = paperA (Real.sqrt (radiusSquared q)) := by
  simp only [horizontalWeight, paperA, baseL_eq_paperL_radius]

theorem centralWeight_eq_paperB {p m : ℕ} (q : Space p m) :
    centralWeight q = paperB (Real.sqrt (radiusSquared q)) := by
  simp only [centralWeight, paperB, baseU_eq_paperU_radius, baseL_eq_paperL_radius]

theorem sphericalWeight_eq_inv_sqrt {p m : ℕ} (q : Space p m) :
    sphericalWeight q = 1 / Real.sqrt (baseU q) := by
  dsimp [sphericalWeight]
  rw [neg_div, Real.rpow_neg (baseU_pos q).le, ← Real.sqrt_eq_rpow, one_div]

/-- The nonsingular correction is exactly the source's Cartesian coefficient
away from the axis.  At the axis its smooth value is one half. -/
theorem axisCorrection_eq_quotient {p m : ℕ} (q : Space p m)
    (hs : radiusSquared q ≠ 0) :
    axisCorrection q = (1 - sphericalWeight q) / radiusSquared q := by
  rw [sphericalWeight_eq_inv_sqrt]
  have hr := Real.sqrt_pos.2 (baseU_pos q)
  have hr2 := Real.sq_sqrt (baseU_pos q).le
  change Real.sqrt (baseU q) ^ 2 = 1 + radiusSquared q at hr2
  dsimp [axisCorrection]
  field_simp [hr.ne', hs, (by linarith : 1 + Real.sqrt (baseU q) ≠ 0)]
  nlinarith

theorem axisCorrection_at_axis {p m : ℕ} (q : Space p m)
    (hs : radiusSquared q = 0) : axisCorrection q = 1 / 2 := by
  norm_num [axisCorrection, baseU, hs]

/-- In the radial direction the two Cartesian terms have coefficient one. -/
theorem sphericalWeight_add_correction {p m : ℕ} (q : Space p m) :
    sphericalWeight q + axisCorrection q * radiusSquared q = 1 := by
  rw [sphericalWeight_eq_inv_sqrt]
  have hr := Real.sqrt_pos.2 (baseU_pos q)
  have hr2 := Real.sq_sqrt (baseU_pos q).le
  change Real.sqrt (baseU q) ^ 2 = 1 + radiusSquared q at hr2
  dsimp [axisCorrection]
  field_simp [hr.ne', (by linarith : 1 + Real.sqrt (baseU q) ≠ 0)]
  nlinarith

/-- Positive continuous bilinear forms in finite dimensions are coercive.
The proof uses compactness of the original norm's unit sphere, so it does
not replace the pre-existing topology or introduce a second norm instance. -/
theorem positive_isCoercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) : IsCoercive B := by
  have hc : Continuous (fun v : E => B v v) := B.continuous.clm_apply continuous_id
  obtain ⟨v0, hv0, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hc.continuousOn
  have hv0norm : ‖v0‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv0
  have hv0ne : v0 ≠ 0 := by intro hz; simp [hz] at hv0norm
  refine ⟨B v0 v0, hpos v0 hv0ne, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), hnorm]
  have hm : B v0 v0 ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hunit
  simp only [map_smul, smul_apply, smul_eq_mul] at hm
  have hh := mul_le_mul_of_nonneg_right hm (mul_self_nonneg ‖v‖)
  convert hh using 1
  · ring
  · field_simp [hnorm]

theorem metricTensor_isCoercive {p m : ℕ} (q : Space p m) : IsCoercive (metricTensor q) :=
  positive_isCoercive (metricTensor q) (metricTensor_positive q)

/-!
The following constructor and tangent trivialization helper are adapted from
TauCeti, `Geometry/Manifold/Riemannian/Coercive.lean`, commit
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (Apache-2.0; authors: The Tau Ceti
contributors). The adaptation is reproduced against this project's pinned
Mathlib; no unchecked theorem or TauCeti axiom is assumed.
-/

open Bundle Bornology
open scoped Manifold Topology

private theorem trivializationAt_symm_vectorSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, E) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, E)) (by simp)

def metricFromCoercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (hg : ContDiff ℝ ∞ g)
    (symm : ∀ x v w, g x v w = g x w v) (coercive : ∀ x, IsCoercive (g x)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x) where
  inner x :=
    let e := tangentSpaceCastModel 𝓘(ℝ, E) x
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (g x)
  symm x v w := symm x _ _
  pos x v hv := by
    obtain ⟨C, hC, h⟩ := coercive x
    let e := tangentSpaceCastModel 𝓘(ℝ, E) x
    have hne : e v ≠ 0 := by
      intro hz
      apply hv
      apply e.injective
      simpa using hz
    have hn : 0 < ‖e v‖ := norm_pos_iff.mpr hne
    exact lt_of_lt_of_le (by positivity) (h (e v))
  isVonNBounded x := by
    obtain ⟨C, hC, h⟩ := coercive x
    let e := tangentSpaceCastModel 𝓘(ℝ, E) x
    refine ((NormedSpace.isVonNBounded_closedBall ℝ E (1 + C⁻¹)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    have hv : g x (e v) (e v) < 1 := by
      simpa [ContinuousLinearEquiv.arrowCongr_apply, e] using hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra! hlt
    have h1 : 1 < ‖e v‖ :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hlt
    have h2 : C * (1 + C⁻¹) < C * ‖e v‖ := mul_lt_mul_of_pos_left hlt hC
    rw [mul_add, mul_inv_cancel₀ hC.ne'] at h2
    nlinarith [h (e v)]
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert hg.contMDiff.contMDiffAt (x := x) using 1
    ext y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_vectorSpace, ContinuousLinearEquiv.arrowCongr_apply]

/-- The actual smooth Riemannian metric on the tangent bundle of the
paper's Cartesian manifold. No completeness or curvature is asserted here. -/
def riemannianMetric (p m : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q) :=
  metricFromCoercive metricTensor (metricTensor_contDiff p m)
    metricTensor_symmetric metricTensor_isCoercive

/-- The constructed tangent-bundle inner product is precisely the displayed
Cartesian tensor, transported through the canonical tangent identification. -/
theorem riemannianMetric_inner (p m : ℕ) (q : Space p m)
    (v w : TangentSpace 𝓘(ℝ, Space p m) q) :
    (riemannianMetric p m).inner q v w =
      metricTensor q (tangentSpaceCastModel 𝓘(ℝ, Space p m) q v)
        (tangentSpaceCastModel 𝓘(ℝ, Space p m) q w) := rfl

#print axioms metricTensor_positive
#print axioms metricTensor_contDiff
#print axioms metricTensor_isCoercive
#print axioms riemannianMetric
#print axioms riemannianMetric_inner

end

end RicciVerification.Cartesian
