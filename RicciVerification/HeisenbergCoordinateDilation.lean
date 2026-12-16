module

public import RicciVerification.HeisenbergCoordinateMeasure
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Actual anisotropic Heisenberg dilation in ordinary product coordinates.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate-measure and continuum-tile planning and
is excluded from independent complete-body reviews of this implementation.
The author ran no Lean, SSH, native checks, logs or Comparator.

The actual source operation and heisenbergDilation are transported through
the owned algebraic pointEquiv. The linear determinant proof reuses pinned
LinearMap.det_prodMap/det_smul and finite-Pi finrank, retaining Johannes
Holzl's, Patrick Massot's, Casper Putz's, Anne Baanen's and the original
Mathlib contributors' Apache2 attribution. Exact arbitrary-set Haar image
scaling reuses Floris van Doorn's and Sebastien Gouezel's EqHaar theorem.

Every rank m, including zero, is included. The determinant is s^(2m+2).
The image-volume theorem is valid for arbitrary sets and every real s:
the pinned theorem also handles singular linear maps. Measurability of an
image is asserted separately, only for measurable source sets and s != 0.
No topology/measure instance is installed on the algebraic source point
type. No CC identification, coarse-cell/dilated-box identification,
boundary-layer estimate, nesting, compactness or classification is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace RicciVerification.HeisenbergCoordinateDilation
noncomputable section
open HeisenbergCoordinateMeasure

def coordinateDilation {m : ℕ} (s : ℝ) (g : CoordinateSpace m) :
    CoordinateSpace m :=
  ((s • g.1.1,s • g.1.2),s^2*g.2)

/-- The actual nested product linear map, with no change of source metric. -/
def coordinateDilationLinear (m : ℕ) (s : ℝ) :
    CoordinateSpace m →ₗ[ℝ] CoordinateSpace m :=
  ((s • (LinearMap.id : CoordinateVector m →ₗ[ℝ] CoordinateVector m)).prodMap
    (s • (LinearMap.id : CoordinateVector m →ₗ[ℝ] CoordinateVector m))).prodMap
      (s^2 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

theorem coordinateDilationLinear_apply {m : ℕ} (s : ℝ) (g : CoordinateSpace m) :
    coordinateDilationLinear m s g=coordinateDilation s g := rfl

theorem pointEquiv_dilation {m : ℕ} (s : ℝ) (g : HeisenbergPoint m) :
    pointEquiv m (heisenbergDilation s g)=
      coordinateDilation s (pointEquiv m g) := rfl

/-- Exact actual source multiplication, including its nonsymmetric central term. -/
theorem coordinateDilation_mul {m : ℕ} (s : ℝ) (a b : CoordinateSpace m) :
    coordinateDilation s (coordinateMul a b)=
      coordinateMul (coordinateDilation s a) (coordinateDilation s b) := by
  have h := congrArg (pointEquiv m)
    (heisenbergDilation_mul s ((pointEquiv m).symm a) ((pointEquiv m).symm b))
  simpa only [pointEquiv_dilation,pointEquiv_mul,Equiv.apply_symm_apply] using h

theorem coordinateDilationLinear_det (m : ℕ) (s : ℝ) :
    LinearMap.det (coordinateDilationLinear m s)=s^(2*m+2) := by
  unfold coordinateDilationLinear
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap]
  simp only [LinearMap.det_smul,LinearMap.det_id,mul_one,
    Module.finrank_pi,Fintype.card_fin,Module.finrank_self,pow_one]
  calc
    s^m*s^m*s^2=s^(m+m+2) := by rw [pow_add,pow_add]
    _=s^(2*m+2) := by congr 1; omega

theorem continuous_coordinateDilation {m : ℕ} (s : ℝ) :
    Continuous (coordinateDilation (m:=m) s) := by
  have hf : coordinateDilation (m:=m) s =
      (fun g : CoordinateSpace m => coordinateDilationLinear m s g) := by
    funext g
    exact (coordinateDilationLinear_apply s g).symm
  rw [hf]
  exact (coordinateDilationLinear m s).continuous_of_finiteDimensional

theorem coordinateDilation_inv_left {m : ℕ} {s : ℝ} (hs : s≠0)
    (g : CoordinateSpace m) :
    coordinateDilation s⁻¹ (coordinateDilation s g)=g := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change s⁻¹*(s*g.1.1 j)=g.1.1 j
      field_simp [hs]
    · funext j
      change s⁻¹*(s*g.1.2 j)=g.1.2 j
      field_simp [hs]
  · change (s⁻¹)^2*(s^2*g.2)=g.2
    field_simp [hs]

theorem coordinateDilation_injective {m : ℕ} {s : ℝ} (hs : s≠0) :
    Function.Injective (coordinateDilation (m:=m) s) := by
  intro p q hpq
  have h := congrArg (coordinateDilation s⁻¹) hpq
  exact ((coordinateDilation_inv_left hs p).symm.trans h).trans
    (coordinateDilation_inv_left hs q)

/-- Image measurability uses the actual nonsingular finite-dimensional equivalence. -/
theorem measurableSet_coordinateDilation_image {m : ℕ} {s : ℝ}
    (hs : s≠0) {A : Set (CoordinateSpace m)} (hA : MeasurableSet A) :
    MeasurableSet (coordinateDilation s '' A) := by
  let f : CoordinateSpace m ≃ₗ[ℝ] CoordinateSpace m :=
    (coordinateDilationLinear m s).equivOfDetNeZero
      (by rw [coordinateDilationLinear_det]; exact pow_ne_zero _ hs)
  change MeasurableSet (f '' A)
  exact f.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hA

/-- The canonical linear-image theorem needs no measurability assumption on A. -/
theorem coordinateDilation_volume_image {m : ℕ} (s : ℝ)
    (A : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m)) (coordinateDilation s '' A)=
      (ENNReal.ofReal |s|)^(2*m+2)*
        (volume : Measure (CoordinateSpace m)) A := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m))
      (volume : Measure (CoordinateVector m))
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (HorizontalSpace m)) (volume : Measure ℝ)
  have h := addHaar_image_linearMap
    (volume : Measure (CoordinateSpace m)) (coordinateDilationLinear m s) A
  change
    (volume : Measure (CoordinateSpace m)) (coordinateDilation s '' A)=
      ENNReal.ofReal |LinearMap.det (coordinateDilationLinear m s)| *
        (volume : Measure (CoordinateSpace m)) A at h
  simpa only [coordinateDilationLinear_det,abs_pow,
    ENNReal.ofReal_pow (abs_nonneg s)] using h

theorem coordinateDilation_volume_image_pos {m : ℕ} {s : ℝ} (hs : 0<s)
    (A : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m)) (coordinateDilation s '' A)=
      (ENNReal.ofReal s)^(2*m+2)*
        (volume : Measure (CoordinateSpace m)) A := by
  simpa only [abs_of_pos hs] using coordinateDilation_volume_image s A

theorem coordinateDilation_unitBox_volume (m : ℕ) (s : ℝ) :
    (volume : Measure (CoordinateSpace m))
        (coordinateDilation s '' coordinateUnitBox m)=
      (ENNReal.ofReal |s|)^(2*m+2) := by
  rw [coordinateDilation_volume_image,coordinateUnitBox_volume,mul_one]

/-- Positive normalization scale, stated directly in ENNReal without finiteness assumptions. -/
theorem coordinateDilation_volume_image_inv {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m)) (coordinateDilation r⁻¹ '' A)=
      (volume : Measure (CoordinateSpace m)) A/(ENNReal.ofReal r)^(2*m+2) := by
  rw [coordinateDilation_volume_image_pos (inv_pos.mpr hr),
    ENNReal.ofReal_inv_of_pos hr,ENNReal.div_eq_inv_mul,ENNReal.inv_pow]

end
end RicciVerification.HeisenbergCoordinateDilation

#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilationLinear
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilationLinear_apply
#print axioms RicciVerification.HeisenbergCoordinateDilation.pointEquiv_dilation
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_mul
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilationLinear_det
#print axioms RicciVerification.HeisenbergCoordinateDilation.continuous_coordinateDilation
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_inv_left
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_injective
#print axioms RicciVerification.HeisenbergCoordinateDilation.measurableSet_coordinateDilation_image
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_volume_image
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_volume_image_pos
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_unitBox_volume
#print axioms RicciVerification.HeisenbergCoordinateDilation.coordinateDilation_volume_image_inv