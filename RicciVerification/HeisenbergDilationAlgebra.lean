module

public import RicciVerification.HeisenbergTileEquivariance
public import RicciVerification.HeisenbergCoordinateDilation
public import RicciVerification.LatticeIntegerDilation
import Mathlib.Tactic.Ring

/-! Exact dilation composition, lattice realification and IDEAL-cell images.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream integer/real dilation, source tiles and continuum
planning, and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

Actual integerDilate and realify are the owned concrete source operations.
Canonical real/integer casts, set-image composition and ring proofs retain
their original pinned Lean/Mathlib authors' Apache2 attribution, including
Mario Carneiro, Jeremy Avigad and the original contributors.
The checked dilation and finite-filling sources are only imported.

All ranks, including zero, and all real dilation parameters are included in
the algebraic composition and image-commutation statements. The
integer-real bridge covers every signed integer scale. The final normalized
application retains positive integer k and positive real r as its intended
geometric domain; its image algebra uses no division cancellation.

CRITICAL SCOPE: idealIntegerCell is a LEFT translate of the actual real
anisotropic dilate of the unit box. It is NOT the true filling of the finite
integer coarse cell. No equality between those sets is asserted; the
actual mismatch belongs to the separate boundary-layer comparison.
No new raw-point instances, CC metric identity, nesting, compactness,
propagation or classification is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set
namespace RicciVerification.HeisenbergDilationAlgebra
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTileMeasure HeisenbergTileEquivariance

theorem coordinateDilation_comp {m : ℕ} (s t : ℝ) (q : CoordinateSpace m) :
    coordinateDilation s (coordinateDilation t q)=coordinateDilation (s*t) q := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change s*(t*q.1.1 j)=(s*t)*q.1.1 j
      ring
    · funext j
      change s*(t*q.1.2 j)=(s*t)*q.1.2 j
      ring
  · change s^2*(t^2*q.2)=(s*t)^2*q.2
    ring

theorem coordinateDilation_image_image {m : ℕ} (s t : ℝ)
    (A : Set (CoordinateSpace m)) :
    coordinateDilation s '' (coordinateDilation t '' A)=
      coordinateDilation (s*t) '' A := by
  rw [Set.image_image]
  have hf :
      (fun q : CoordinateSpace m => coordinateDilation s (coordinateDilation t q))=
        coordinateDilation (s*t) :=
    funext (fun q => coordinateDilation_comp s t q)
  rw [hf]

theorem realify_integerDilate {m : ℕ} (k : ℤ) (q : Lattice.Point m) :
    Lattice.realify (Lattice.integerDilate k q)=
      heisenbergDilation (k : ℝ) (Lattice.realify q) := by
  apply HeisenbergPoint.ext
  · funext j
    change ((k*q.x j : ℤ) : ℝ)=(k : ℝ)*(q.x j : ℝ)
    exact Int.cast_mul k (q.x j)
  · funext j
    change ((k*q.y j : ℤ) : ℝ)=(k : ℝ)*(q.y j : ℝ)
    exact Int.cast_mul k (q.y j)
  · change ((k*k*q.z : ℤ) : ℝ)=(k : ℝ)^2*(q.z : ℝ)
    simp only [Int.cast_mul,pow_two]

theorem pointEquiv_realify_integerDilate {m : ℕ} (k : ℤ) (q : Lattice.Point m) :
    pointEquiv m (Lattice.realify (Lattice.integerDilate k q))=
      coordinateDilation (k : ℝ) (pointEquiv m (Lattice.realify q)) := by
  rw [realify_integerDilate,pointEquiv_dilation]

theorem coordinateDilation_leftTranslation {m : ℕ} (s : ℝ)
    (a q : CoordinateSpace m) :
    coordinateDilation s (coordinateLeftTranslation a q)=
      coordinateLeftTranslation (coordinateDilation s a) (coordinateDilation s q) :=
  coordinateDilation_mul s a q

theorem coordinateDilation_leftTranslation_image {m : ℕ} (s : ℝ)
    (a : CoordinateSpace m) (A : Set (CoordinateSpace m)) :
    coordinateDilation s '' (coordinateLeftTranslation a '' A)=
      coordinateLeftTranslation (coordinateDilation s a) '' (coordinateDilation s '' A) := by
  rw [Set.image_image,Set.image_image]
  congr 1
  funext q
  exact coordinateDilation_leftTranslation s a q

/-- An IDEAL real dilated box, not a finite union of actual unit tiles. -/
def idealIntegerCell {m : ℕ} (k : ℤ) (q : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  coordinateLeftTranslation
      (pointEquiv m (Lattice.realify (Lattice.integerDilate k q))) ''
    (coordinateDilation (k : ℝ) '' coordinateUnitBox m)

theorem idealIntegerCell_eq_dilation_tile {m : ℕ} (k : ℤ) (q : Lattice.Point m) :
    idealIntegerCell k q=coordinateDilation (k : ℝ) '' coordinateUnitTile q := by
  unfold idealIntegerCell
  rw [pointEquiv_realify_integerDilate]
  calc
    _=coordinateDilation (k : ℝ) ''
        (coordinateLeftTranslation (pointEquiv m (Lattice.realify q)) ''
          coordinateUnitBox m) :=
      (coordinateDilation_leftTranslation_image (k : ℝ)
        (pointEquiv m (Lattice.realify q)) (coordinateUnitBox m)).symm
    _=_ := by rw [coordinateUnitTile_eq_leftTranslation_image]

theorem dilation_idealIntegerCell_image {m : ℕ} (s : ℝ)
    (k : ℤ) (q : Lattice.Point m) :
    coordinateDilation s '' idealIntegerCell k q=
      coordinateDilation (s*(k : ℝ)) '' coordinateUnitTile q := by
  rw [idealIntegerCell_eq_dilation_tile,coordinateDilation_image_image]

/-- The exact intended positive-scale normalized IDEAL-cell identity. -/
theorem normalized_idealIntegerCell_of_pos {m : ℕ} {k : ℤ} (_hk : 0<k)
    {r : ℝ} (_hr : 0<r) (q : Lattice.Point m) :
    coordinateDilation r⁻¹ '' idealIntegerCell k q=
      coordinateDilation ((k : ℝ)/r) '' coordinateUnitTile q := by
  rw [dilation_idealIntegerCell_image]
  have hs : r⁻¹*(k : ℝ)=(k : ℝ)/r := by
    rw [div_eq_mul_inv,mul_comm]
  rw [hs]

end
end RicciVerification.HeisenbergDilationAlgebra

#print axioms RicciVerification.HeisenbergDilationAlgebra.coordinateDilation_comp
#print axioms RicciVerification.HeisenbergDilationAlgebra.coordinateDilation_image_image
#print axioms RicciVerification.HeisenbergDilationAlgebra.realify_integerDilate
#print axioms RicciVerification.HeisenbergDilationAlgebra.pointEquiv_realify_integerDilate
#print axioms RicciVerification.HeisenbergDilationAlgebra.coordinateDilation_leftTranslation
#print axioms RicciVerification.HeisenbergDilationAlgebra.coordinateDilation_leftTranslation_image
#print axioms RicciVerification.HeisenbergDilationAlgebra.idealIntegerCell
#print axioms RicciVerification.HeisenbergDilationAlgebra.idealIntegerCell_eq_dilation_tile
#print axioms RicciVerification.HeisenbergDilationAlgebra.dilation_idealIntegerCell_image
#print axioms RicciVerification.HeisenbergDilationAlgebra.normalized_idealIntegerCell_of_pos