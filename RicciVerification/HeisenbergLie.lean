module

public import RicciVerification.Heisenberg
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual smooth Heisenberg vector fields and Mathlib's differential Lie bracket.
The Frechet calculus infrastructure is reused from Sebastien Gouezel's
Mathlib vector-field development, under Apache-2.0. -/

@[expose] public section

open scoped BigOperators ContDiff
namespace RicciVerification
noncomputable section

abbrev HeisenbergCoordinates (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ) × ℝ

def heisCentralInjection (m : ℕ) : ℝ →L[ℝ] HeisenbergCoordinates m :=
  (ContinuousLinearMap.inr ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ)).comp
    (ContinuousLinearMap.inr ℝ (Fin m → ℝ) ℝ)

def heisXCoordinate {m : ℕ} (j : Fin m) : HeisenbergCoordinates m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ))

def heisYLinear {m : ℕ} (j : Fin m) :
    HeisenbergCoordinates m →L[ℝ] HeisenbergCoordinates m :=
  (heisCentralInjection m).comp (heisXCoordinate j)

@[simp] theorem heisCentralInjection_apply {m : ℕ} (t : ℝ) :
    heisCentralInjection m t = (0, 0, t) := rfl

@[simp] theorem heisXCoordinate_apply {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) : heisXCoordinate j h = h.1 j := rfl

@[simp] theorem heisYLinear_apply {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) : heisYLinear j h = (0, 0, h.1 j) := rfl

/-- The field `partial_(x_j)`. -/
def heisXField {m : ℕ} (j : Fin m) (_ : HeisenbergCoordinates m) :
    HeisenbergCoordinates m := (Pi.single j 1, 0, 0)

/-- The field `partial_(y_j) + x_j partial_z`. -/
def heisYField {m : ℕ} (j : Fin m) (h : HeisenbergCoordinates m) :
    HeisenbergCoordinates m := heisYLinear j h + (0, Pi.single j 1, 0)

/-- The central field `partial_z`. -/
def heisZField {m : ℕ} (_ : HeisenbergCoordinates m) :
    HeisenbergCoordinates m := (0, 0, 1)

@[simp] theorem heisYField_apply {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) :
    heisYField j h = (0, Pi.single j 1, h.1 j) := by
  simp [heisYField]

theorem hasFDerivAt_heisYField {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) :
    HasFDerivAt (heisYField j) (heisYLinear j) h := by
  exact (heisYLinear j).hasFDerivAt.add_const (0, Pi.single j 1, 0)

@[simp] theorem fderiv_heisYField {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) :
    fderiv ℝ (heisYField j) h = heisYLinear j :=
  (hasFDerivAt_heisYField j h).fderiv

@[simp] theorem fderiv_heisXField {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) :
    fderiv ℝ (heisXField j) h = 0 := by
  exact fderiv_const_apply (Pi.single j 1, 0, 0)

@[simp] theorem fderiv_heisZField {m : ℕ} (h : HeisenbergCoordinates m) :
    fderiv ℝ heisZField h = 0 := by
  exact fderiv_const_apply (0, 0, 1)

theorem contDiff_heisXField {m : ℕ} (j : Fin m) (n : ℕ∞ω) :
    ContDiff ℝ n (heisXField j) := contDiff_const

theorem contDiff_heisYField {m : ℕ} (j : Fin m) (n : ℕ∞ω) :
    ContDiff ℝ n (heisYField j) :=
  (heisYLinear j).contDiff.add contDiff_const

theorem contDiff_heisZField (m : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (@heisZField m) := contDiff_const

/-- Differential brackets in the source's nonsymmetric coordinates. -/
theorem lieBracket_heisXY {m : ℕ} (i j : Fin m)
    (h : HeisenbergCoordinates m) :
    VectorField.lieBracket ℝ (heisXField i) (heisYField j) h =
      (if i = j then (1 : ℝ) else 0) • heisZField h := by
  rw [VectorField.lieBracket, fderiv_heisYField, fderiv_heisXField]
  by_cases hij : i = j
  · subst j
    simp [heisXField, heisZField]
  · simp [heisXField, heisZField, hij, Ne.symm hij]

theorem lieBracket_heisXX {m : ℕ} (i j : Fin m)
    (h : HeisenbergCoordinates m) :
    VectorField.lieBracket ℝ (heisXField i) (heisXField j) h = 0 := by
  simp [VectorField.lieBracket]

theorem lieBracket_heisYY {m : ℕ} (i j : Fin m)
    (h : HeisenbergCoordinates m) :
    VectorField.lieBracket ℝ (heisYField i) (heisYField j) h = 0 := by
  simp [VectorField.lieBracket]

theorem lieBracket_heisXZ {m : ℕ} (i : Fin m)
    (h : HeisenbergCoordinates m) :
    VectorField.lieBracket ℝ (heisXField i) heisZField h = 0 := by
  simp [VectorField.lieBracket]

theorem lieBracket_heisYZ {m : ℕ} (i : Fin m)
    (h : HeisenbergCoordinates m) :
    VectorField.lieBracket ℝ (heisYField i) heisZField h = 0 := by
  simp [VectorField.lieBracket, heisZField]

/-- The source contact one-form evaluated on an actual tangent vector. -/
def heisTheta {m : ℕ} (h v : HeisenbergCoordinates m) : ℝ :=
  v.2.2 - ∑ j, h.1 j * v.2.1 j

@[simp] theorem heisTheta_X {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) : heisTheta h (heisXField j h) = 0 := by
  simp [heisTheta, heisXField]

@[simp] theorem heisTheta_Y {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) : heisTheta h (heisYField j h) = 0 := by
  classical
  simp [heisTheta, Pi.single_apply]

@[simp] theorem heisTheta_Z {m : ℕ} (h : HeisenbergCoordinates m) :
    heisTheta h (heisZField h) = 1 := by
  simp [heisTheta, heisZField]

end
end RicciVerification
