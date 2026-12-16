module

public import RicciVerification.HeisenbergUnitTiles
public import RicciVerification.HeisenbergCoordinateMeasure

/-! Actual unit-tile images in explicit finite-product coordinates.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in the upstream unit-tile and coordinate-measure construction
and is excluded from independent complete-body reviews of this module.
The author ran no Lean, SSH, native checks, logs or Comparator.

The source tile order is exactly realify(q) times the bounded remainder.
Measurability and mass one come from the actual coordinate left measurable
equivalence and canonical finite-Pi/product Lebesgue volume. Mathlib
measurable-equivalence image and measure-preserving APIs retain their
original Johannes Holzl, Mario Carneiro, Yury Kudryashov and Floris van Doorn
Apache2 attribution through the imported supplier.

No topology or measure instance is installed on the algebraic source
HeisenbergPoint type. No CC identification, real dilated-coarse-box equality,
coherent nesting, compactness or monotone-set classification is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory MeasureTheory.Measure

namespace RicciVerification.HeisenbergUnitTileMeasure
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergUnitTiles

theorem pointEquiv_mem_unitBox_iff {m : ℕ} (c : HeisenbergPoint m) :
    pointEquiv m c∈coordinateUnitBox m ↔ IsUnitTileRemainder c := by
  rw [mem_coordinateUnitBox] <;> rfl

/-- Only the coordinate image receives a measure in this module. -/
def coordinateUnitTile {m : ℕ} (q : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  (pointEquiv m) '' (unitTile q)

/-- Exact image identity, retaining the actual LEFT source multiplication. -/
theorem coordinateUnitTile_eq_left_image {m : ℕ} (q : Lattice.Point m) :
    coordinateUnitTile q =
      coordinateLeftMeasurableEquiv (pointEquiv m (Lattice.realify q)) ''
        coordinateUnitBox m := by
  unfold coordinateUnitTile
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    rcases hg with ⟨c,hc,hp⟩
    refine ⟨pointEquiv m c,(pointEquiv_mem_unitBox_iff c).mpr hc,?_⟩
    change coordinateMul
      (pointEquiv m (Lattice.realify q)) (pointEquiv m c)=pointEquiv m g
    rw [←pointEquiv_mul,hp]
  · rintro ⟨c,hc,he⟩
    have hcu : IsUnitTileRemainder ((pointEquiv m).symm c) := by
      apply (pointEquiv_mem_unitBox_iff ((pointEquiv m).symm c)).mp
      simpa only [Equiv.apply_symm_apply] using hc
    refine ⟨heisenbergMul (Lattice.realify q) ((pointEquiv m).symm c),
      ⟨(pointEquiv m).symm c,hcu,rfl⟩,?_⟩
    rw [pointEquiv_mul,Equiv.apply_symm_apply]
    change coordinateMul (pointEquiv m (Lattice.realify q)) c=u at he
    exact he

theorem measurableSet_coordinateUnitTile {m : ℕ} (q : Lattice.Point m) :
    MeasurableSet (coordinateUnitTile q) := by
  rw [coordinateUnitTile_eq_left_image]
  exact (coordinateLeftMeasurableEquiv
    (pointEquiv m (Lattice.realify q))).measurableSet_image.mpr
      (measurableSet_coordinateUnitBox m)

theorem coordinateUnitTile_volume {m : ℕ} (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (coordinateUnitTile q)=1 := by
  rw [coordinateUnitTile_eq_left_image,
    coordinateLeftMeasurableEquiv_volume_image,coordinateUnitBox_volume]

end
end RicciVerification.HeisenbergUnitTileMeasure

#print axioms RicciVerification.HeisenbergUnitTileMeasure.pointEquiv_mem_unitBox_iff
#print axioms RicciVerification.HeisenbergUnitTileMeasure.coordinateUnitTile
#print axioms RicciVerification.HeisenbergUnitTileMeasure.coordinateUnitTile_eq_left_image
#print axioms RicciVerification.HeisenbergUnitTileMeasure.measurableSet_coordinateUnitTile
#print axioms RicciVerification.HeisenbergUnitTileMeasure.coordinateUnitTile_volume