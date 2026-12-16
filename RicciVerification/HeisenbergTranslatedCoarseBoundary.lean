module

public import RicciVerification.HeisenbergTileEquivariance
public import RicciVerification.HeisenbergDilationAlgebra
public import RicciVerification.HeisenbergCoarseFilledBoundary
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Actual translated coarse fillings versus IDEAL normalized real cells.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream tile, coarse-boundary, dilation and common-ambient
planning and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

The actual finite filling retains its LEFT lattice translation. Exact
equivariance is the owned TileEquivariance supplier; the boundary-layer
bound is the owned CoarseFilledBoundary supplier. Canonical set-image
symmetric-difference identities retain Mario Carneiro's and the original
Lean/Mathlib contributors' Apache2 attribution. Arbitrary-set image-volume
identities retain Floris van Doorn's, Sebastien Gouezel's, Yury Kudryashov's,
Johannes Holzl's and the original contributors' attribution through the
owned coordinate-measure/dilation suppliers.

Every rank, including zero, every signed lattice anchor, k >= 1 and r > 0
are included in the bounds. LEFT translation preserves the exact error
volume; actual inverse dilation multiplies it by r^(-(2m+2)). No
measure-preservation of dilation is assumed. Injectivity is used only to
transport symmetric differences through the nonzero dilation image.

CRITICAL SCOPE: the true finite filling and IDEAL translated real box are
separate sets. The final application compares the actual filling anchored
at integerDilate k q with the ideal dilation delta_(k/r) of the actual
unit tile q by a quantitative error bound; no equality of the true and
ideal cells is asserted. No new raw-point instances, CC identification,
nesting, compactness, propagation, classification or Naor--Young endpoint
is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal symmDiff

namespace RicciVerification.HeisenbergTranslatedCoarseBoundary
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTileMeasure HeisenbergFilledCuts HeisenbergCoarseFilling
open HeisenbergTileEquivariance HeisenbergDilationAlgebra

/-- Actual finite union of LEFT unit tiles at the translated finite representatives. -/
def translatedCoarseFilling {m : ℕ} (k : ℕ) (a : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  filledCut ((Lattice.coarseRepresentatives m k).map (Equiv.mulLeft a).toEmbedding)

/-- IDEAL translated real anisotropic box, kept distinct from the actual filling. -/
def translatedIdealBox {m : ℕ} (k : ℕ) (a : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  coordinateLeftTranslation (pointEquiv m (Lattice.realify a)) '' dilatedUnitBox m k

theorem translatedCoarseFilling_eq_left_image {m : ℕ}
    (k : ℕ) (a : Lattice.Point m) :
    translatedCoarseFilling k a=
      coordinateLeftTranslation (pointEquiv m (Lattice.realify a)) '' filledCoarseCell m k :=
  filledCut_map_mulLeft a (Lattice.coarseRepresentatives m k)

/-- Exact arbitrary-set symmetric-difference volume under the actual LEFT translation. -/
theorem leftTranslation_symmDiff_volume {m : ℕ} (a : CoordinateSpace m)
    (A B : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m))
        ((coordinateLeftTranslation a '' A) ∆ (coordinateLeftTranslation a '' B))=
      (volume : Measure (CoordinateSpace m)) (A∆B) := by
  change
    (volume : Measure (CoordinateSpace m))
        ((coordinateLeftMeasurableEquiv a '' A) ∆
          (coordinateLeftMeasurableEquiv a '' B))=
      (volume : Measure (CoordinateSpace m)) (A∆B)
  rw [←Set.image_symmDiff (coordinateLeftMeasurableEquiv a).injective,
    coordinateLeftMeasurableEquiv_volume_image]

theorem translatedCoarseFilling_symmDiff_volume_eq {m : ℕ}
    (k : ℕ) (a : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m))
        (translatedCoarseFilling k a∆translatedIdealBox k a)=
      (volume : Measure (CoordinateSpace m))
        (filledCoarseCell m k∆dilatedUnitBox m k) := by
  rw [translatedCoarseFilling_eq_left_image,translatedIdealBox]
  exact leftTranslation_symmDiff_volume
    (pointEquiv m (Lattice.realify a)) (filledCoarseCell m k) (dilatedUnitBox m k)

theorem translatedCoarseFilling_symmDiff_volume_le {m k : ℕ}
    (hk : 1≤k) (a : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m))
        (translatedCoarseFilling k a∆translatedIdealBox k a)≤
      2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1) := by
  rw [translatedCoarseFilling_symmDiff_volume_eq]
  exact filledCoarseCell_symmDiff_volume_le hk

theorem translatedCoarseFilling_H5_symmDiff_volume_le {k : ℕ}
    (hk : 1≤k) (a : Lattice.Point 2) :
    (volume : Measure (CoordinateSpace 2))
        (translatedCoarseFilling k a∆translatedIdealBox k a)≤
      4*(k : ℝ≥0∞)^5 := by
  rw [translatedCoarseFilling_symmDiff_volume_eq]
  exact filledCoarseCell_H5_symmDiff_volume_le hk

def normalizedTranslatedCoarseFilling {m : ℕ} (r : ℝ)
    (k : ℕ) (a : Lattice.Point m) : Set (CoordinateSpace m) :=
  coordinateDilation r⁻¹ '' translatedCoarseFilling k a

def normalizedTranslatedIdealBox {m : ℕ} (r : ℝ)
    (k : ℕ) (a : Lattice.Point m) : Set (CoordinateSpace m) :=
  coordinateDilation r⁻¹ '' translatedIdealBox k a

/-- Exact nonzero-dilation image scaling, with no set measurability premise. -/
theorem inverseDilation_symmDiff_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (A B : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m))
        ((coordinateDilation r⁻¹ '' A) ∆ (coordinateDilation r⁻¹ '' B))=
      (volume : Measure (CoordinateSpace m)) (A∆B)/(ENNReal.ofReal r)^(2*m+2) := by
  rw [←Set.image_symmDiff (coordinateDilation_injective (inv_ne_zero hr.ne')),
    coordinateDilation_volume_image_inv hr]

theorem normalizedTranslatedCoarseFilling_symmDiff_volume_eq {m : ℕ}
    {r : ℝ} (hr : 0<r) (k : ℕ) (a : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m))
        (normalizedTranslatedCoarseFilling r k a∆normalizedTranslatedIdealBox r k a)=
      (volume : Measure (CoordinateSpace m))
        (filledCoarseCell m k∆dilatedUnitBox m k)/(ENNReal.ofReal r)^(2*m+2) := by
  unfold normalizedTranslatedCoarseFilling normalizedTranslatedIdealBox
  rw [inverseDilation_symmDiff_volume hr,translatedCoarseFilling_symmDiff_volume_eq]

theorem normalizedTranslatedCoarseFilling_symmDiff_volume_le {m k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r) (a : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m))
        (normalizedTranslatedCoarseFilling r k a∆normalizedTranslatedIdealBox r k a)≤
      (2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1))/(ENNReal.ofReal r)^(2*m+2) := by
  rw [normalizedTranslatedCoarseFilling_symmDiff_volume_eq hr]
  exact ENNReal.div_le_div_right (filledCoarseCell_symmDiff_volume_le hk) _

theorem normalizedTranslatedCoarseFilling_H5_symmDiff_volume_le {k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r) (a : Lattice.Point 2) :
    (volume : Measure (CoordinateSpace 2))
        (normalizedTranslatedCoarseFilling r k a∆normalizedTranslatedIdealBox r k a)≤
      (4*(k : ℝ≥0∞)^5)/(ENNReal.ofReal r)^6 := by
  have h := normalizedTranslatedCoarseFilling_symmDiff_volume_le (m:=2) hk hr a
  norm_num at h ⊢
  exact h

/-- Only the normalized IDEAL comparison set equals delta_(k/r) of tile q. -/
theorem normalizedTranslatedIdealBox_integerDilate {m k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r) (q : Lattice.Point m) :
    normalizedTranslatedIdealBox r k (Lattice.integerDilate (k : ℤ) q)=
      coordinateDilation ((k : ℝ)/r) '' coordinateUnitTile q := by
  have hkZ : (0 : ℤ)<(k : ℤ) := by
    exact_mod_cast (show 0<k by omega)
  have h := normalized_idealIntegerCell_of_pos hkZ hr q
  simpa only [normalizedTranslatedIdealBox,translatedIdealBox,dilatedUnitBox,
    idealIntegerCell,Int.cast_natCast] using h

/-- Actual translated finite filling versus the identified IDEAL tile at every rank. -/
theorem normalizedCoarseFilling_tile_symmDiff_volume_le {m k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r) (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m))
        ((coordinateDilation r⁻¹ ''
          filledCut ((Lattice.coarseRepresentatives m k).map
            (Equiv.mulLeft (Lattice.integerDilate (k : ℤ) q)).toEmbedding)) ∆
          (coordinateDilation ((k : ℝ)/r) '' coordinateUnitTile q))≤
      (2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1))/(ENNReal.ofReal r)^(2*m+2) := by
  change
    (volume : Measure (CoordinateSpace m))
        (normalizedTranslatedCoarseFilling r k (Lattice.integerDilate (k : ℤ) q) ∆
          (coordinateDilation ((k : ℝ)/r) '' coordinateUnitTile q))≤_
  rw [←normalizedTranslatedIdealBox_integerDilate hk hr q]
  exact normalizedTranslatedCoarseFilling_symmDiff_volume_le hk hr
    (Lattice.integerDilate (k : ℤ) q)

theorem normalizedCoarseFilling_H5_tile_symmDiff_volume_le {k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r) (q : Lattice.Point 2) :
    (volume : Measure (CoordinateSpace 2))
        ((coordinateDilation r⁻¹ ''
          filledCut ((Lattice.coarseRepresentatives 2 k).map
            (Equiv.mulLeft (Lattice.integerDilate (k : ℤ) q)).toEmbedding)) ∆
          (coordinateDilation ((k : ℝ)/r) '' coordinateUnitTile q))≤
      (4*(k : ℝ≥0∞)^5)/(ENNReal.ofReal r)^6 := by
  have h := normalizedCoarseFilling_tile_symmDiff_volume_le (m:=2) hk hr q
  norm_num at h ⊢
  exact h

end
end RicciVerification.HeisenbergTranslatedCoarseBoundary

#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.translatedCoarseFilling
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.translatedIdealBox
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.translatedCoarseFilling_eq_left_image
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.leftTranslation_symmDiff_volume
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.translatedCoarseFilling_symmDiff_volume_eq
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.translatedCoarseFilling_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.translatedCoarseFilling_H5_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedTranslatedCoarseFilling
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedTranslatedIdealBox
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.inverseDilation_symmDiff_volume
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedTranslatedCoarseFilling_symmDiff_volume_eq
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedTranslatedCoarseFilling_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedTranslatedCoarseFilling_H5_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedTranslatedIdealBox_integerDilate
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedCoarseFilling_tile_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergTranslatedCoarseBoundary.normalizedCoarseFilling_H5_tile_symmDiff_volume_le