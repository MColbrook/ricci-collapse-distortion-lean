module

public import RicciVerification.MetricTensor
public import RicciVerification.HeisenbergLie
public import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Ring

/-! The radial-Heisenberg base is the `p=0` Cartesian metric. Its first
block is exactly `dr²`. All pairings below concern the actual tensor. -/

@[expose] public section

open scoped BigOperators ContDiff
namespace RicciVerification.Reduced
noncomputable section

abbrev Space (m : ℕ) := Cartesian.Space 0 m
def radial {m : ℕ} (q : Space m) : ℝ := q.1 0

theorem radiusSquared_eq {m : ℕ} (q : Space m) :
    Cartesian.radiusSquared q = (radial q) ^ 2 := by
  simp [Cartesian.radiusSquared, radial]

theorem baseU_eq {m : ℕ} (q : Space m) : Cartesian.baseU q = paperU (radial q) := by
  simp only [Cartesian.baseU, radiusSquared_eq, paperU]

theorem baseL_eq {m : ℕ} (q : Space m) : Cartesian.baseL q = paperL (radial q) := by
  simp only [Cartesian.baseL, baseU_eq, paperL]

theorem horizontalWeight_eq {m : ℕ} (q : Space m) :
    Cartesian.horizontalWeight q = paperA (radial q) := by
  simp only [Cartesian.horizontalWeight, baseL_eq, paperA]

theorem centralWeight_eq {m : ℕ} (q : Space m) :
    Cartesian.centralWeight q = paperB (radial q) := by
  simp only [Cartesian.centralWeight, baseU_eq, baseL_eq, paperB]

theorem metricTensor_apply {m : ℕ} (q v w : Space m) :
    Cartesian.metricTensor q v w = radial v * radial w +
      (paperA (radial q)) ^ 2 *
        ((∑ i, v.2.1 i * w.2.1 i) + ∑ i, v.2.2.1 i * w.2.2.1 i) +
      (paperB (radial q)) ^ 2 * (heisTheta q.2 v.2 * heisTheta q.2 w.2) := by
  have hc := Cartesian.sphericalWeight_add_correction q
  rw [radiusSquared_eq] at hc
  rw [Cartesian.metricTensor_apply, horizontalWeight_eq, centralWeight_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, radial, heisTheta] at *
  have hrad : Cartesian.sphericalWeight q * (v.1 0 * w.1 0) +
      Cartesian.axisCorrection q * ((q.1 0 * v.1 0) * (q.1 0 * w.1 0)) =
      v.1 0 * w.1 0 := by
    calc
      _ = (Cartesian.sphericalWeight q + Cartesian.axisCorrection q * (q.1 0) ^ 2) *
          (v.1 0 * w.1 0) := by ring
      _ = _ := by rw [hc, one_mul]
  rw [hrad]

def R {m : ℕ} (_ : Space m) : Space m := (1, 0, 0, 0)
def X {m : ℕ} (i : Fin m) (_ : Space m) : Space m := (0, Pi.single i 1, 0, 0)
def YLinear {m : ℕ} (i : Fin m) : Space m →L[ℝ] Space m :=
  (ContinuousLinearMap.inr ℝ (Fin 1 → ℝ) (HeisenbergCoordinates m)).comp
    ((heisYLinear i).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (HeisenbergCoordinates m)))
def Y {m : ℕ} (i : Fin m) (q : Space m) : Space m :=
  YLinear i q + (0, 0, Pi.single i 1, 0)
def Z {m : ℕ} (_ : Space m) : Space m := (0, 0, 0, 1)

@[simp] theorem YLinear_apply {m : ℕ} (i : Fin m) (q : Space m) :
    YLinear i q = (0, 0, 0, q.2.1 i) := rfl

@[simp] theorem Y_apply {m : ℕ} (i : Fin m) (q : Space m) :
    Y i q = (0, 0, Pi.single i 1, q.2.1 i) := by
  ext <;> simp [Y]

theorem hasFDerivAt_Y {m : ℕ} (i : Fin m) (q : Space m) :
    HasFDerivAt (Y i) (YLinear i) q :=
  (YLinear i).hasFDerivAt.add_const _

@[simp] theorem fderiv_Y {m : ℕ} (i : Fin m) (q : Space m) :
    fderiv ℝ (Y i) q = YLinear i := (hasFDerivAt_Y i q).fderiv

@[simp] theorem fderiv_R {m : ℕ} (q : Space m) : fderiv ℝ R q = 0 := by
  exact fderiv_const_apply _
@[simp] theorem fderiv_X {m : ℕ} (i : Fin m) (q : Space m) :
    fderiv ℝ (X i) q = 0 := by exact fderiv_const_apply _
@[simp] theorem fderiv_Z {m : ℕ} (q : Space m) : fderiv ℝ Z q = 0 := by
  exact fderiv_const_apply _

theorem contDiff_R (m : ℕ) (n : ℕ∞ω) : ContDiff ℝ n (@R m) := contDiff_const
theorem contDiff_X {m : ℕ} (i : Fin m) (n : ℕ∞ω) : ContDiff ℝ n (X i) := contDiff_const
theorem contDiff_Y {m : ℕ} (i : Fin m) (n : ℕ∞ω) : ContDiff ℝ n (Y i) :=
  (YLinear i).contDiff.add contDiff_const
theorem contDiff_Z (m : ℕ) (n : ℕ∞ω) : ContDiff ℝ n (@Z m) := contDiff_const

theorem lieBracket_XY {m : ℕ} (i j : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ (X i) (Y j) q = (if i = j then (1 : ℝ) else 0) • Z q := by
  rw [VectorField.lieBracket, fderiv_Y, fderiv_X]
  by_cases hij : i = j
  · subst j; simp [X, Z]
  · simp [X, Z, hij, Ne.symm hij]

theorem lieBracket_RY {m : ℕ} (j : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ R (Y j) q = 0 := by
  simp [VectorField.lieBracket, R]
theorem lieBracket_RX {m : ℕ} (j : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ R (X j) q = 0 := by simp [VectorField.lieBracket]
theorem lieBracket_RZ {m : ℕ} (q : Space m) :
    VectorField.lieBracket ℝ R Z q = 0 := by simp [VectorField.lieBracket]
theorem lieBracket_XX {m : ℕ} (i j : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ (X i) (X j) q = 0 := by simp [VectorField.lieBracket]
theorem lieBracket_YY {m : ℕ} (i j : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ (Y i) (Y j) q = 0 := by simp [VectorField.lieBracket]
theorem lieBracket_XZ {m : ℕ} (i : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ (X i) Z q = 0 := by simp [VectorField.lieBracket]
theorem lieBracket_YZ {m : ℕ} (i : Fin m) (q : Space m) :
    VectorField.lieBracket ℝ (Y i) Z q = 0 := by simp [VectorField.lieBracket, Z]

@[simp] theorem metric_RR {m : ℕ} (q : Space m) :
    Cartesian.metricTensor q (R q) (R q) = 1 := by
  simp [metricTensor_apply, R, radial, heisTheta]

@[simp] theorem metric_XX {m : ℕ} (i j : Fin m) (q : Space m) :
    Cartesian.metricTensor q (X i q) (X j q) =
      if i = j then (paperA (radial q)) ^ 2 else 0 := by
  classical
  by_cases hij : i = j
  · subst j; simp [metricTensor_apply, X, radial, heisTheta, Pi.single_apply]
  · simp [metricTensor_apply, X, radial, heisTheta, Pi.single_apply, hij, Ne.symm hij]

@[simp] theorem metric_YY {m : ℕ} (i j : Fin m) (q : Space m) :
    Cartesian.metricTensor q (Y i q) (Y j q) =
      if i = j then (paperA (radial q)) ^ 2 else 0 := by
  classical
  by_cases hij : i = j
  · subst j; simp [metricTensor_apply, radial, heisTheta, Pi.single_apply]
  · simp [metricTensor_apply, radial, heisTheta, Pi.single_apply, hij, Ne.symm hij]

@[simp] theorem metric_ZZ {m : ℕ} (q : Space m) :
    Cartesian.metricTensor q (Z q) (Z q) = (paperB (radial q)) ^ 2 := by
  simp [metricTensor_apply, Z, radial, heisTheta]

@[simp] theorem metric_RX {m : ℕ} (i : Fin m) (q : Space m) :
    Cartesian.metricTensor q (R q) (X i q) = 0 := by
  simp [metricTensor_apply, R, X, radial, heisTheta]
@[simp] theorem metric_RY {m : ℕ} (i : Fin m) (q : Space m) :
    Cartesian.metricTensor q (R q) (Y i q) = 0 := by
  simp [metricTensor_apply, R, radial, heisTheta]
@[simp] theorem metric_RZ {m : ℕ} (q : Space m) :
    Cartesian.metricTensor q (R q) (Z q) = 0 := by
  simp [metricTensor_apply, R, Z, radial, heisTheta]
@[simp] theorem metric_XY {m : ℕ} (i j : Fin m) (q : Space m) :
    Cartesian.metricTensor q (X i q) (Y j q) = 0 := by
  simp [metricTensor_apply, X, radial, heisTheta]
@[simp] theorem metric_XZ {m : ℕ} (i : Fin m) (q : Space m) :
    Cartesian.metricTensor q (X i q) (Z q) = 0 := by
  simp [metricTensor_apply, X, Z, radial, heisTheta]
@[simp] theorem metric_YZ {m : ℕ} (i : Fin m) (q : Space m) :
    Cartesian.metricTensor q (Y i q) (Z q) = 0 := by
  classical
  simp [metricTensor_apply, Z, radial, heisTheta, Pi.single_apply]

end
end RicciVerification.Reduced
