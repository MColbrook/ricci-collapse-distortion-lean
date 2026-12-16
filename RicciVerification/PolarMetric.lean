module

public import RicciVerification.MetricTensor
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Actual derivative and metric pairing of the polar parametrization

The map is `(r,(u,x,y,z)) ↦ (r*u,x,y,z)` on ambient Cartesian spaces.
Its Fréchet derivative is computed using Mathlib's kernel-checked product
and scalar-multiplication rules.  On unit directions `u` and tangent
variations orthogonal to `u`, its pullback of the actual Cartesian tensor
has exactly the paper's `dr² + f² g_S + a² (dx²+dy²) + b² theta²` pairing.

This is the derivative and tensor identity underlying polar coordinates.
It does not by itself construct a sphere-chart diffeomorphism, prove a
length-space isometry, compute curvature, or establish completeness.
Mathlib's Fréchet derivative rules are reused with attribution to the
Mathlib contributors (Apache-2.0).
-/

@[expose] public section

open scoped BigOperators ContDiff

set_option synthInstance.maxHeartbeats 200000

namespace RicciVerification.Cartesian

noncomputable section

/-- Polar multiplication in the first factor, with the Heisenberg coordinates unchanged. -/
def polarMap {p m : ℕ} (rq : ℝ × Space p m) : Space p m :=
  (rq.1 • rq.2.1, rq.2.2)

/-- The derivative sends `(t,v)` to `(r*v_u+t*u,v_x,v_y,v_z)`. -/
def polarDerivative {p m : ℕ} (r : ℝ) (q : Space p m) :
    (ℝ × Space p m) →L[ℝ] Space p m :=
  (r • ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (ContinuousLinearMap.fst ℝ ℝ (Space p m)).smulRight q.1).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem polarDerivative_apply {p m : ℕ} (r t : ℝ) (q v : Space p m) :
    polarDerivative r q (t, v) = (r • v.1 + t • q.1, v.2) := rfl

/-- The derivative is the actual Fréchet derivative of the ambient polar map. -/
theorem polarMap_hasFDerivAt {p m : ℕ} (r : ℝ) (q : Space p m) :
    HasFDerivAt polarMap (polarDerivative r q) (r, q) := by
  have hr : HasFDerivAt (fun z : ℝ × Space p m => z.1)
      (ContinuousLinearMap.fst ℝ ℝ (Space p m)) (r, q) := hasFDerivAt_fst
  have hu : HasFDerivAt (fun z : ℝ × Space p m => z.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      (r, q) := hasFDerivAt_fst.comp (r, q) hasFDerivAt_snd
  have hh : HasFDerivAt (fun z : ℝ × Space p m => z.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      (r, q) := hasFDerivAt_snd.comp (r, q) hasFDerivAt_snd
  exact (hr.smul hu).prodMk hh

theorem polarMap_fderiv {p m : ℕ} (r : ℝ) (q : Space p m) :
    fderiv ℝ polarMap (r, q) = polarDerivative r q :=
  (polarMap_hasFDerivAt r q).fderiv

theorem polarMap_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@polarMap p m) := by
  unfold polarMap
  fun_prop

theorem polarMap_radiusSquared {p m : ℕ} (r : ℝ) (q : Space p m)
    (hu : ∑ i, (q.1 i) ^ 2 = 1) : radiusSquared (polarMap (r, q)) = r ^ 2 := by
  simp only [radiusSquared, polarMap, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, hu, mul_one]

theorem polarMap_baseU {p m : ℕ} (r : ℝ) (q : Space p m)
    (hu : ∑ i, (q.1 i) ^ 2 = 1) : baseU (polarMap (r, q)) = paperU r := by
  simp only [baseU, polarMap_radiusSquared r q hu, paperU]

theorem polarMap_baseL {p m : ℕ} (r : ℝ) (q : Space p m)
    (hu : ∑ i, (q.1 i) ^ 2 = 1) : baseL (polarMap (r, q)) = paperL r := by
  simp only [baseL, polarMap_baseU r q hu, paperL]

theorem polarMap_weights {p m : ℕ} (r : ℝ) (q : Space p m)
    (hu : ∑ i, (q.1 i) ^ 2 = 1) :
    sphericalWeight (polarMap (r, q)) = paperU r ^ (-(1 : ℝ) / 2) ∧
    horizontalWeight (polarMap (r, q)) = paperA r ∧
    centralWeight (polarMap (r, q)) = paperB r := by
  simp only [sphericalWeight, horizontalWeight, centralWeight, polarMap_baseU r q hu,
    polarMap_baseL r q hu, paperA, paperB, and_self]

/-- The squared spherical warp has exactly the source exponent. -/
theorem paperF_square (r : ℝ) :
    (paperF r) ^ 2 = r ^ 2 * paperU r ^ (-(1 : ℝ) / 2) := by
  have hp : (paperU r ^ (-(1 : ℝ) / 4)) ^ 2 = paperU r ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast (paperU_pos r).le]
    congr 1
    norm_num
  simp only [paperF, mul_pow, hp]

private theorem sum_polar_pair {k : ℕ} (u v w : Fin k → ℝ) (r t s : ℝ) :
    (∑ i, (r * v i + t * u i) * (r * w i + s * u i)) =
      r ^ 2 * (∑ i, v i * w i) + (r * s) * (∑ i, v i * u i) +
        (t * r) * (∑ i, u i * w i) + (t * s) * (∑ i, (u i) ^ 2) := by
  calc
    _ = ∑ i, (r ^ 2 * (v i * w i) + (r * s) * (v i * u i) +
        (t * r) * (u i * w i) + (t * s) * (u i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem sum_polar_radial {k : ℕ} (u v : Fin k → ℝ) (r t : ℝ) :
    (∑ i, (r * u i) * (r * v i + t * u i)) =
      r ^ 2 * (∑ i, u i * v i) + (r * t) * (∑ i, (u i) ^ 2) := by
  calc
    _ = ∑ i, (r ^ 2 * (u i * v i) + (r * t) * (u i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem polar_pair_algebra {D K r : ℝ} (hc : D + K * r ^ 2 = 1)
    (V t s AH BZ : ℝ) :
    D * (r ^ 2 * V + t * s) + K * ((r * t) * (r * s)) + AH + BZ =
      t * s + r ^ 2 * D * V + AH + BZ := by
  have heq : D * (r ^ 2 * V + t * s) + K * ((r * t) * (r * s)) =
      (D + K * r ^ 2) * (t * s) + r ^ 2 * D * V := by ring
  rw [heq, hc, one_mul]

/-- Pulling back the genuine Cartesian tensor along the genuine derivative
gives the exact source's bilinear polar formula on tangent variations.
The assumptions are the unit-sphere equation and its linear tangent equation. -/
theorem polar_metric_pullback {p m : ℕ} {r : ℝ} (_hr : 0 < r)
    (q v w : Space p m) (t s : ℝ)
    (hu : ∑ i, (q.1 i) ^ 2 = 1)
    (hv : ∑ i, q.1 i * v.1 i = 0)
    (hw : ∑ i, q.1 i * w.1 i = 0) :
    metricTensor (polarMap (r, q))
      (fderiv ℝ polarMap (r, q) (t, v)) (fderiv ℝ polarMap (r, q) (s, w)) =
      t * s + (paperF r) ^ 2 * (∑ i, v.1 i * w.1 i) +
      (paperA r) ^ 2 * ((∑ i, v.2.1 i * w.2.1 i) +
        ∑ i, v.2.2.1 i * w.2.2.1 i) +
      (paperB r) ^ 2 *
        ((v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i) *
         (w.2.2.2 - ∑ i, q.2.1 i * w.2.2.1 i)) := by
  have hvu : ∑ i, v.1 i * q.1 i = 0 := by simpa only [mul_comm] using hv
  have hpair := sum_polar_pair q.1 v.1 w.1 r t s
  simp only [hvu, hw, hu, mul_zero, add_zero, mul_one] at hpair
  have hradv := sum_polar_radial q.1 v.1 r t
  simp only [hv, hu, mul_zero, zero_add, mul_one] at hradv
  have hradw := sum_polar_radial q.1 w.1 r s
  simp only [hw, hu, mul_zero, zero_add, mul_one] at hradw
  have hcoef := sphericalWeight_add_correction (polarMap (r, q))
  rw [polarMap_radiusSquared r q hu] at hcoef
  obtain ⟨hD, hA, hB⟩ := polarMap_weights r q hu
  simp only [polarMap_fderiv, polarDerivative_apply]
  rw [metricTensor_apply]
  simp only [polarMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpair, hradv, hradw]
  change sphericalWeight (polarMap (r, q)) * _ + axisCorrection (polarMap (r, q)) * _ +
    horizontalWeight (polarMap (r, q)) ^ 2 * _ + centralWeight (polarMap (r, q)) ^ 2 * _ = _
  rw [hA, hB, paperF_square]
  rw [← hD]
  exact polar_pair_algebra hcoef _ _ _ _ _

#print axioms polarMap_hasFDerivAt
#print axioms polar_metric_pullback

end

end RicciVerification.Cartesian
