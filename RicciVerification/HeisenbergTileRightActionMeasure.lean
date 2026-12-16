module

public import RicciVerification.HeisenbergTileRightAction
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Data.Set.Image

/-! Actual measurability and volume preservation of the right tile-index action.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream exact tile actions, unit partitions, coordinate
translations and discrete sampling planning and is excluded from
independent complete-body reviews of this implementation. The author ran
no Lean, SSH, native checks, logs or Comparator.

The scaled cells are the ACTUAL index fibers. They equal measurable
preimages of the owned LEFT unit tiles under delta_r, cover the whole
coordinate space, and are pairwise disjoint. The lattice index type is
proved countable from its finite integer-coordinate embedding.

On the cell p the exact action is the actual left coordinate translation
by delta_(r inverse)(realify((p*a)*p inverse)). This is a globally
volume-preserving left translation, and it maps that cell exactly to
the cell p*a. The action's preimage of any set is the countable union of
the actual cellwise translation preimages. This proves measurability;
the same proof for a inverse gives a genuine measurable equivalence.

For every measurable target set, canonical measure_iUnion decomposes
its preimage into the disjoint measurable source pieces. The owned
actual left-translation image-volume theorem identifies each piece's
measure with the target-cell intersection. Canonical nonnegative tsum
reindexing by the genuine bijection p |-> p*a and the exact target
partition finish the proof of preimage-volume equality. This constructs
MeasurePreserving without assuming it, without a dilation-preservation
premise, and without a finite-volume or summability assumption.

All ranks including zero, all signed lattice a, all coordinate points
and every positive real r are included. The equivalence is measurable,
not claimed continuous. There is no CC isometry, flow-limit, phase/
halfspace classification or NY endpoint assertion. Countability,
countable measurable unions, measure_iUnion and tsum reindexing retain
the pinned Mathlib/Lean Apache2 attribution, including Mario Carneiro,
Johannes Holzl and Yury Kudryashov through the explicit imports. Actual
left-translation volume and all owned unit-tile/action suppliers retain
their separately recorded original source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

open Set Function MeasureTheory
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergTileRightActionMeasure
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTiles HeisenbergUnitTileMeasure HeisenbergTileLift
open HeisenbergTileRightAction

theorem latticePoint_countable (m : ℕ) : Countable (Lattice.Point m) := by
  have hi : Function.Injective
      (fun p : Lattice.Point m => ((p.x,p.y),p.z)) := by
    intro p q hpq
    apply Lattice.Point.ext
    · exact congrArg (fun v : ((Fin m→ℤ)×(Fin m→ℤ))×ℤ => v.1.1) hpq
    · exact congrArg (fun v : ((Fin m→ℤ)×(Fin m→ℤ))×ℤ => v.1.2) hpq
    · exact congrArg (fun v : ((Fin m→ℤ)×(Fin m→ℤ))×ℤ => v.2) hpq
  exact hi.countable

def scaledTileCell {m : ℕ} (r : ℝ) (p : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  {x | scaledTileIndex r x=p}

theorem scaledTileCell_eq_preimage {m : ℕ} (r : ℝ) (p : Lattice.Point m) :
    scaledTileCell r p=coordinateDilation r ⁻¹' coordinateUnitTile p := by
  ext x
  change scaledTileIndex r x=p ↔ coordinateDilation r x∈coordinateUnitTile p
  rw [mem_coordinateUnitTile_iff_index]
  rfl

theorem measurableSet_scaledTileCell {m : ℕ} (r : ℝ) (p : Lattice.Point m) :
    MeasurableSet (scaledTileCell r p) := by
  rw [scaledTileCell_eq_preimage]
  exact (measurableSet_coordinateUnitTile p).preimage
    (continuous_coordinateDilation r).measurable

theorem scaledTileCells_cover (m : ℕ) (r : ℝ) :
    (⋃p : Lattice.Point m,scaledTileCell r p)=Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    exact Set.mem_iUnion.mpr ⟨scaledTileIndex r x,rfl⟩

theorem scaledTileCells_disjoint {m : ℕ} (r : ℝ) {p q : Lattice.Point m}
    (hpq : p≠q) : Disjoint (scaledTileCell r p) (scaledTileCell r q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hp : scaledTileIndex r x=p := hx
  have hq : scaledTileIndex r x=q := hy
  exact hpq (hp.symm.trans hq)

theorem tileRightAction_mapsTo_cell {m : ℕ} {r : ℝ} (hr : 0<r)
    (a p : Lattice.Point m) :
    MapsTo (tileRightAction r a) (scaledTileCell r p) (scaledTileCell r (p*a)) := by
  intro x hx
  have hp : scaledTileIndex r x=p := hx
  change scaledTileIndex r (tileRightAction r a x)=p*a
  rw [tileRightAction_index hr,hp]

theorem tileRightAction_image_cell {m : ℕ} {r : ℝ} (hr : 0<r)
    (a p : Lattice.Point m) :
    tileRightAction r a '' scaledTileCell r p=scaledTileCell r (p*a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact tileRightAction_mapsTo_cell hr a p hx
  · intro hy
    have hyi : scaledTileIndex r y=p*a := hy
    refine ⟨tileRightAction r a⁻¹ y,?_,tileRightAction_inv_right hr a y⟩
    change scaledTileIndex r (tileRightAction r a⁻¹ y)=p
    rw [tileRightAction_index hr,hyi]
    simp only [mul_assoc,mul_inv_cancel,mul_one]

def tilePieceShift {m : ℕ} (r : ℝ) (a p : Lattice.Point m) : CoordinateSpace m :=
  coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify ((p*a)*p⁻¹)))

theorem tilePieceShift_reconstruct {m : ℕ} (r : ℝ)
    (a p : Lattice.Point m) (c : HeisenbergPoint m) :
    coordinateLeftTranslation (tilePieceShift r a p) (tileReconstruct r p c)=
      tileReconstruct r (p*a) c := by
  unfold tilePieceShift tileReconstruct coordinateLeftTranslation
  rw [←coordinateDilation_mul,←pointEquiv_mul,←heisenbergMul_assoc,←Lattice.realify_mul]
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem tileRightAction_eq_left_on_cell {m : ℕ} {r : ℝ} (hr : 0<r)
    (a p : Lattice.Point m) (x : CoordinateSpace m) (hx : x∈scaledTileCell r p) :
    tileRightAction r a x=coordinateLeftTranslation (tilePieceShift r a p) x := by
  have hp : scaledTileIndex r x=p := hx
  have hfactor : tileReconstruct r p (scaledTileRemainder r x)=x := by
    simpa only [hp] using tileReconstruct_factorization hr x
  calc
    _=tileReconstruct r (p*a) (scaledTileRemainder r x) := by
      unfold tileRightAction
      rw [hp]
    _=coordinateLeftTranslation (tilePieceShift r a p)
        (tileReconstruct r p (scaledTileRemainder r x)) :=
      (tilePieceShift_reconstruct r a p (scaledTileRemainder r x)).symm
    _=_ := by rw [hfactor]

theorem tilePieceShift_image_cell {m : ℕ} {r : ℝ} (hr : 0<r)
    (a p : Lattice.Point m) :
    coordinateLeftTranslation (tilePieceShift r a p) '' scaledTileCell r p=
      scaledTileCell r (p*a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := tileRightAction_mapsTo_cell hr a p hx
    rwa [tileRightAction_eq_left_on_cell hr a p x hx] at h
  · intro hy
    have hy' : y∈tileRightAction r a '' scaledTileCell r p := by
      rw [tileRightAction_image_cell hr a p]
      exact hy
    rcases hy' with ⟨x,hx,hxy⟩
    refine ⟨x,hx,?_⟩
    rw [←tileRightAction_eq_left_on_cell hr a p x hx]
    exact hxy

theorem tileRightAction_preimage_eq_iUnion {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (B : Set (CoordinateSpace m)) :
    tileRightAction r a ⁻¹' B=
      ⋃p : Lattice.Point m,scaledTileCell r p∩
        coordinateLeftTranslation (tilePieceShift r a p) ⁻¹' B := by
  ext x
  constructor
  · intro hx
    refine Set.mem_iUnion.mpr ⟨scaledTileIndex r x,rfl,?_⟩
    change coordinateLeftTranslation (tilePieceShift r a (scaledTileIndex r x)) x∈B
    rw [←tileRightAction_eq_left_on_cell hr a (scaledTileIndex r x) x rfl]
    exact hx
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p,hp,hB⟩
    change tileRightAction r a x∈B
    rw [tileRightAction_eq_left_on_cell hr a p x hp]
    exact hB

theorem measurable_tileRightAction {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) : Measurable (tileRightAction r a) := by
  letI : Countable (Lattice.Point m) := latticePoint_countable m
  intro B hB
  rw [tileRightAction_preimage_eq_iUnion hr a B]
  exact MeasurableSet.iUnion (fun p =>
    (measurableSet_scaledTileCell r p).inter
      (hB.preimage (coordinateLeftTranslation_measurePreserving (tilePieceShift r a p)).measurable))

/-- Actual measurable equivalence, with the already proved inverse action. -/
def tileRightMeasurableEquiv {m : ℕ} {r : ℝ} (hr : 0<r) (a : Lattice.Point m) :
    CoordinateSpace m≃ᵐCoordinateSpace m where
  toEquiv := tileRightEquiv hr a
  measurable_toFun := measurable_tileRightAction hr a
  measurable_invFun := measurable_tileRightAction hr a⁻¹

theorem tilePiece_preimage_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (a p : Lattice.Point m) (B : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m))
      (scaledTileCell r p∩coordinateLeftTranslation (tilePieceShift r a p) ⁻¹' B)=
        (volume : Measure (CoordinateSpace m)) (scaledTileCell r (p*a)∩B) := by
  have himage :
      coordinateLeftTranslation (tilePieceShift r a p) ''
          (scaledTileCell r p∩coordinateLeftTranslation (tilePieceShift r a p) ⁻¹' B)=
        scaledTileCell r (p*a)∩B := by
    rw [Set.image_inter_preimage,tilePieceShift_image_cell hr a p]
  calc
    _=(volume : Measure (CoordinateSpace m))
        (coordinateLeftTranslation (tilePieceShift r a p) ''
          (scaledTileCell r p∩coordinateLeftTranslation (tilePieceShift r a p) ⁻¹' B)) :=
      (coordinateLeftMeasurableEquiv_volume_image (tilePieceShift r a p)
        (scaledTileCell r p∩coordinateLeftTranslation (tilePieceShift r a p) ⁻¹' B)).symm
    _=_ := congrArg (fun S : Set (CoordinateSpace m) =>
      (volume : Measure (CoordinateSpace m)) S) himage

theorem scaledTile_inter_iUnion {m : ℕ} (r : ℝ) (B : Set (CoordinateSpace m)) :
    (⋃p : Lattice.Point m,scaledTileCell r p∩B)=B := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p,_hp,hB⟩
    exact hB
  · intro hx
    exact Set.mem_iUnion.mpr ⟨scaledTileIndex r x,rfl,hx⟩

/-- The actual measurable target preimage has exactly the original volume. -/
theorem tileRightAction_preimage_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (B : Set (CoordinateSpace m)) (hB : MeasurableSet B) :
    (volume : Measure (CoordinateSpace m)) (tileRightAction r a ⁻¹' B)=
      (volume : Measure (CoordinateSpace m)) B := by
  letI : Countable (Lattice.Point m) := latticePoint_countable m
  let L : Lattice.Point m→CoordinateSpace m→CoordinateSpace m :=
    fun p => coordinateLeftTranslation (tilePieceShift r a p)
  let S : Lattice.Point m→Set (CoordinateSpace m) :=
    fun p => scaledTileCell r p∩L p ⁻¹' B
  let U : Lattice.Point m→Set (CoordinateSpace m) := fun p => scaledTileCell r p∩B
  have hSm (p : Lattice.Point m) : MeasurableSet (S p) :=
    (measurableSet_scaledTileCell r p).inter
      (hB.preimage (coordinateLeftTranslation_measurePreserving (tilePieceShift r a p)).measurable)
  have hUm (p : Lattice.Point m) : MeasurableSet (U p) :=
    (measurableSet_scaledTileCell r p).inter hB
  have hSd : Pairwise (fun p q => Disjoint (S p) (S q)) := by
    intro p q hpq
    exact (scaledTileCells_disjoint r hpq).mono inter_subset_left inter_subset_left
  have hUd : Pairwise (fun p q => Disjoint (U p) (U q)) := by
    intro p q hpq
    exact (scaledTileCells_disjoint r hpq).mono inter_subset_left inter_subset_left
  calc
    _=(volume : Measure (CoordinateSpace m)) (⋃p : Lattice.Point m,S p) :=
      congrArg (fun S : Set (CoordinateSpace m) => (volume : Measure (CoordinateSpace m)) S)
        (tileRightAction_preimage_eq_iUnion hr a B)
    _=∑'p : Lattice.Point m,(volume : Measure (CoordinateSpace m)) (S p) :=
      measure_iUnion hSd hSm
    _=∑'p : Lattice.Point m,(volume : Measure (CoordinateSpace m)) (U (p*a)) :=
      tsum_congr (fun p => tilePiece_preimage_volume hr a p B)
    _=∑'p : Lattice.Point m,(volume : Measure (CoordinateSpace m)) (U p) :=
      tsum_comp_eq_tsum_of_bijective (Equiv.mulRight a).bijective
        (fun p => (volume : Measure (CoordinateSpace m)) (U p))
    _=(volume : Measure (CoordinateSpace m)) (⋃p : Lattice.Point m,U p) :=
      (measure_iUnion hUd hUm).symm
    _=_ := congrArg (fun S : Set (CoordinateSpace m) =>
      (volume : Measure (CoordinateSpace m)) S) (scaledTile_inter_iUnion r B)

theorem tileRightAction_measurePreserving {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) :
    MeasurePreserving (tileRightAction r a)
      (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m)) := by
  have hf := measurable_tileRightAction hr a
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hf hB]
  exact tileRightAction_preimage_volume hr a B hB

theorem tileRightMeasurableEquiv_measurePreserving {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) :
    MeasurePreserving (tileRightMeasurableEquiv hr a)
      (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m)) :=
  tileRightAction_measurePreserving hr a

end
end RicciVerification.HeisenbergTileRightActionMeasure

#print axioms RicciVerification.HeisenbergTileRightActionMeasure.latticePoint_countable
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.scaledTileCell
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.scaledTileCell_eq_preimage
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.measurableSet_scaledTileCell
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.scaledTileCells_cover
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.scaledTileCells_disjoint
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightAction_mapsTo_cell
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightAction_image_cell
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tilePieceShift
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tilePieceShift_reconstruct
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightAction_eq_left_on_cell
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tilePieceShift_image_cell
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightAction_preimage_eq_iUnion
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.measurable_tileRightAction
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightMeasurableEquiv
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tilePiece_preimage_volume
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.scaledTile_inter_iUnion
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightAction_preimage_volume
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightAction_measurePreserving
#print axioms RicciVerification.HeisenbergTileRightActionMeasure.tileRightMeasurableEquiv_measurePreserving