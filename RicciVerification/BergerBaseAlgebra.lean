module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pointwise connection-difference algebra for a varying Berger metric. No
connection or curvature is defined by a claimed formula here: the actual
geometric application must prove the reference derivatives and use
Levi-Civita uniqueness. A general symmetric bilinear form is used to avoid
any ambiguity between different norm/metric instances on a tangent space.
Mathlib's bilinear-map and proof-producing algebra infrastructure is reused
under Apache-2.0.
-/

@[expose] public section

namespace RicciVerification.BergerBaseAlgebra
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def horizontal (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V x y : E) : ℝ :=
  g x y - g R x * g R y - g V x * g V y

def horizontalVector (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V x : E) : E :=
  x - g R x • R - g V x • V

def metric (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (A B : ℝ) (x y : E) : ℝ :=
  A * g x y + (1 - A) * g R x * g R y + (B - A) * g V x * g V y

def shape (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (A B Ap Bp : ℝ) (x : E) : E :=
  (Ap / (2 * A)) • horizontalVector g R V x + (Bp / (2 * B) * g V x) • V

def shapeForm (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (Ap Bp : ℝ) (x y : E) : ℝ :=
  (Ap * horizontal g R V x y + Bp * g V x * g V y) / 2

def difference (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (φ : E →ₗ[ℝ] E)
    (A B Ap Bp : ℝ) (u y : E) : E :=
  g R u • shape g R V A B Ap Bp y + g R y • shape g R V A B Ap Bp u -
    shapeForm g R V Ap Bp u y • R +
    (B / A - 1) • (g V y • φ u + g V u • φ y)

theorem metric_add_left (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (A B : ℝ) (x x' y : E) :
    metric g R V A B (x + x') y = metric g R V A B x y + metric g R V A B x' y := by
  simp [metric, map_add]
  ring

theorem metric_sub_left (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (A B : ℝ) (x x' y : E) :
    metric g R V A B (x - x') y = metric g R V A B x y - metric g R V A B x' y := by
  simp [metric, map_sub]
  ring

theorem metric_smul_left (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (A B t : ℝ) (x y : E) :
    metric g R V A B (t • x) y = t * metric g R V A B x y := by
  simp [metric, map_smul]
  ring

theorem metric_symm (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ x y, g x y = g y x) (R V : E) (A B : ℝ) (x y : E) :
    metric g R V A B x y = metric g R V A B y x := by
  unfold metric
  rw [hSym x y]
  ring

theorem shapeForm_symm (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ x y, g x y = g y x) (R V : E) (Ap Bp : ℝ) (x y : E) :
    shapeForm g R V Ap Bp x y = shapeForm g R V Ap Bp y x := by
  unfold shapeForm horizontal
  rw [hSym x y]
  ring

theorem difference_symm (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ x y, g x y = g y x) (R V : E) (φ : E →ₗ[ℝ] E)
    (A B Ap Bp : ℝ) (u y : E) :
    difference g R V φ A B Ap Bp u y = difference g R V φ A B Ap Bp y u := by
  simp only [difference, smul_add]
  rw [shapeForm_symm g hSym R V Ap Bp y u]
  abel

section Orthogonal

variable (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hSym : ∀ x y, g x y = g y x)
  (R V : E) (hRR : g R R = 1) (hVV : g V V = 1) (hRV : g R V = 0)

include hSym hRR hRV in
theorem metric_radial (A B : ℝ) (y : E) : metric g R V A B R y = g R y := by
  have hVR : g V R = 0 := (hSym V R).trans hRV
  simp only [metric, hRR, hVR]
  ring

include hVV hRV in
theorem metric_vertical (A B : ℝ) (y : E) : metric g R V A B V y = B * g V y := by
  simp only [metric, hVV, hRV]
  ring

include hSym hRR hVV hRV in
theorem metric_horizontalVector (A B : ℝ) (x y : E) :
    metric g R V A B (horizontalVector g R V x) y = A * horizontal g R V x y := by
  simp only [horizontalVector, metric_sub_left, metric_smul_left,
    metric_radial g hSym R V hRR hRV, metric_vertical g R V hVV hRV]
  unfold metric horizontal
  ring

include hSym hRR hVV hRV in
theorem metric_shape {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (Ap Bp : ℝ) (x y : E) :
    metric g R V A B (shape g R V A B Ap Bp x) y = shapeForm g R V Ap Bp x y := by
  simp only [shape, metric_add_left, metric_smul_left,
    metric_horizontalVector g hSym R V hRR hVV hRV, metric_vertical g R V hVV hRV]
  unfold shapeForm
  field_simp [hA, hB]

variable (φ : E →ₗ[ℝ] E) (hφ : ∀ x y, g (φ x) y = -g x (φ y))
  (hφR : φ R = 0) (hφV : φ V = 0)

include hφ hφR in
theorem radial_phi (x : E) : g R (φ x) = 0 := by
  have h := hφ R x
  rw [hφR] at h
  simpa using h.symm

include hφ hφV in
theorem vertical_phi (x : E) : g V (φ x) = 0 := by
  have h := hφ V x
  rw [hφV] at h
  simpa using h.symm

include hφ hφR hφV in
theorem metric_phi (A B : ℝ) (x y : E) :
    metric g R V A B (φ x) y = A * g (φ x) y := by
  simp only [metric, radial_phi g R φ hφ hφR, vertical_phi g V φ hφ hφV]
  ring

include hSym hRR hVV hRV hφ hφR hφV in
theorem metric_difference {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (Ap Bp : ℝ) (u y z : E) :
    metric g R V A B (difference g R V φ A B Ap Bp u y) z =
      g R u * shapeForm g R V Ap Bp y z + g R y * shapeForm g R V Ap Bp u z -
        shapeForm g R V Ap Bp u y * g R z +
        (B / A - 1) * A * (g V y * g (φ u) z + g V u * g (φ y) z) := by
  simp only [difference, metric_add_left, metric_sub_left, metric_smul_left,
    metric_shape g hSym R V hRR hVV hRV hA hB,
    metric_radial g hSym R V hRR hRV, metric_phi g R V φ hφ hφR hφV]
  ring

include hSym hRR hVV hRV hφ hφR hφV in
/-- The exact derivative identity needed for compatibility of the actual
varying-base Levi-Civita candidate. The geometric derivative is not assumed
to equal the left side in this algebraic lemma. -/
theorem difference_compatibility {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (Ap Bp : ℝ) (u y z : E) :
    metric g R V A B (difference g R V φ A B Ap Bp u y) z +
      metric g R V A B y (difference g R V φ A B Ap Bp u z) =
      Ap * g R u * horizontal g R V y z + Bp * g R u * g V y * g V z +
        (B - A) * (g (φ u) y * g V z + g V y * g (φ u) z) := by
  rw [metric_symm g hSym R V A B y (difference g R V φ A B Ap Bp u z)]
  rw [metric_difference g hSym R V hRR hVV hRV φ hφ hφR hφV hA hB,
    metric_difference g hSym R V hRR hVV hRV φ hφ hφR hφV hA hB]
  rw [shapeForm_symm g hSym R V Ap Bp z y]
  have hφzy : g (φ z) y = -g (φ y) z := by rw [hφ z y, hSym z (φ y)]
  rw [hφzy]
  unfold shapeForm
  field_simp [hA]
  ring

end Orthogonal
end
end RicciVerification.BergerBaseAlgebra
