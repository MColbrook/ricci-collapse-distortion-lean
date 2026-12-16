module

public import RicciVerification.HeisenbergFilledCuts
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! Finite real lattice functions lifted by the actual LEFT unit-tile index.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate tiles, finite fillings and continuum
planning, and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

The finite indicator identity uses the actual signed tile-index fiber
equivalence. Integrability is proved termwise from each measurable tile's
actual volume one. Real Bochner finite-sum and indicator integrals retain
Zhouhang Zhou's, Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's and
the original Mathlib contributors' Apache2 attribution. Finsupp support
and finite-sum APIs retain their original pinned Lean/Mathlib attribution.

All ranks m, including zero, are included. The target is the complete real
normed space, and the source measure is only the canonical ordinary product
volume on CoordinateSpace m. No raw HeisenbergPoint measure/topology
instance, Finsupp norm/isometry, quotient L1 isometry, compactness, halfspace
classification or Naor--Young endpoint is assumed or asserted.
No coarse-cell boundary comparison is a premise of these integral identities. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace RicciVerification.HeisenbergTileLift
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergUnitTiles HeisenbergUnitTileMeasure
open HeisenbergFilledCuts

/-- A purely finite partition identity. Measurability and integration are not premises. -/
theorem finiteIndex_indicator_sum {X I : Type*} [DecidableEq I]
    (index : X→I) (U : I→Set X)
    (hU : ∀q x,x∈U q ↔ index x=q)
    (s : Finset I) (a : I→ℝ) (hzero : ∀q,q∉s→a q=0) :
    (fun x => a (index x))=
      fun x => ∑q∈s,(U q).indicator (fun _ : X => a q) x := by
  classical
  funext x
  let q := index x
  have hxq : x∈U q := (hU q x).mpr rfl
  symm
  calc
    (∑p∈s,(U p).indicator (fun _ : X => a p) x)=
        (U q).indicator (fun _ : X => a q) x := by
      apply Finset.sum_eq_single q
      · intro p _ hpq
        have hnot : x∉U p := by
          intro hxp
          exact hpq ((hU p x).mp hxp).symm
        exact Set.indicator_of_notMem hnot _
      · intro hq
        rw [Set.indicator_of_mem hxq,hzero q hq]
    _=a (index x) := Set.indicator_of_mem hxq _

def coordinateTileIndex {m : ℕ} (x : CoordinateSpace m) : Lattice.Point m :=
  latticeTileIndex ((pointEquiv m).symm x)

theorem mem_coordinateUnitTile_iff_index {m : ℕ} (q : Lattice.Point m)
    (x : CoordinateSpace m) :
    x∈coordinateUnitTile q ↔ coordinateTileIndex x=q :=
  mem_coordinateUnitTile_iff q x

def tileLift {m : ℕ} (f : Lattice.Point m →₀ ℝ) (x : CoordinateSpace m) : ℝ :=
  f (coordinateTileIndex x)

theorem tileLift_apply {m : ℕ} (f : Lattice.Point m →₀ ℝ)
    (x : CoordinateSpace m) :
    tileLift f x=f (latticeTileIndex ((pointEquiv m).symm x)) := rfl

theorem tileLift_eq_sum {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    tileLift f=
      fun x => ∑q∈f.support,
        (coordinateUnitTile q).indicator (fun _ : CoordinateSpace m => f q) x := by
  exact finiteIndex_indicator_sum coordinateTileIndex coordinateUnitTile
    mem_coordinateUnitTile_iff_index f.support (fun q => f q)
    (fun q hq => Finsupp.notMem_support_iff.mp hq)

theorem norm_tileLift_eq_sum {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    (fun x => ‖tileLift f x‖)=
      fun x => ∑q∈f.support,
        (coordinateUnitTile q).indicator (fun _ : CoordinateSpace m => |f q|) x := by
  have h := finiteIndex_indicator_sum coordinateTileIndex coordinateUnitTile
    mem_coordinateUnitTile_iff_index f.support (fun q => |f q|)
    (by intro q hq; rw [Finsupp.notMem_support_iff.mp hq,abs_zero])
  simpa only [tileLift,Real.norm_eq_abs] using h

theorem tileLift_eq_zero_of_not_mem_filledCut {m : ℕ}
    (f : Lattice.Point m →₀ ℝ) (x : CoordinateSpace m)
    (hx : x∉filledCut f.support) : tileLift f x=0 := by
  change f (coordinateTileIndex x)=0
  apply Finsupp.notMem_support_iff.mp
  intro hq
  exact hx ((mem_filledCut f.support x).mpr hq)

theorem measurable_tileLift {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    Measurable (tileLift f) := by
  rw [tileLift_eq_sum]
  exact f.support.measurable_sum
    (fun q _ => measurable_const.indicator (measurableSet_coordinateUnitTile q))

theorem integrable_unitTile_indicator_const {m : ℕ} (q : Lattice.Point m) (a : ℝ) :
    Integrable
      ((coordinateUnitTile q).indicator (fun _ : CoordinateSpace m => a))
      (volume : Measure (CoordinateSpace m)) := by
  have hc :
      IntegrableOn (fun _ : CoordinateSpace m => a) (coordinateUnitTile q)
        (volume : Measure (CoordinateSpace m)) :=
    integrableOn_const (by rw [coordinateUnitTile_volume]; exact ENNReal.one_ne_top)
  exact hc.integrable_indicator (measurableSet_coordinateUnitTile q)

theorem integral_unitTile_indicator_const {m : ℕ} (q : Lattice.Point m) (a : ℝ) :
    (∫x : CoordinateSpace m,
      (coordinateUnitTile q).indicator (fun _ : CoordinateSpace m => a) x ∂volume)=a := by
  rw [integral_indicator_const a (measurableSet_coordinateUnitTile q)]
  change ((volume : Measure (CoordinateSpace m)) (coordinateUnitTile q)).toReal • a=a
  rw [coordinateUnitTile_volume,ENNReal.toReal_one,one_smul]

theorem integrable_tileLift {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    Integrable (tileLift f) (volume : Measure (CoordinateSpace m)) := by
  rw [tileLift_eq_sum]
  exact integrable_finsetSum f.support
    (fun q _ => integrable_unitTile_indicator_const q (f q))

theorem integrable_norm_tileLift {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    Integrable (fun x => ‖tileLift f x‖) (volume : Measure (CoordinateSpace m)) :=
  (integrable_tileLift f).norm

theorem integral_tileLift {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    (∫x : CoordinateSpace m,tileLift f x ∂volume)=∑q∈f.support,f q := by
  rw [tileLift_eq_sum,
    integral_finsetSum f.support
      (fun q _ => integrable_unitTile_indicator_const q (f q))]
  simp only [integral_unitTile_indicator_const]

theorem integral_norm_tileLift {m : ℕ} (f : Lattice.Point m →₀ ℝ) :
    (∫x : CoordinateSpace m,‖tileLift f x‖ ∂volume)=∑q∈f.support,|f q| := by
  rw [norm_tileLift_eq_sum,
    integral_finsetSum f.support
      (fun q _ => integrable_unitTile_indicator_const q |f q|)]
  simp only [integral_unitTile_indicator_const]

end
end RicciVerification.HeisenbergTileLift

#print axioms RicciVerification.HeisenbergTileLift.finiteIndex_indicator_sum
#print axioms RicciVerification.HeisenbergTileLift.coordinateTileIndex
#print axioms RicciVerification.HeisenbergTileLift.mem_coordinateUnitTile_iff_index
#print axioms RicciVerification.HeisenbergTileLift.tileLift
#print axioms RicciVerification.HeisenbergTileLift.tileLift_apply
#print axioms RicciVerification.HeisenbergTileLift.tileLift_eq_sum
#print axioms RicciVerification.HeisenbergTileLift.norm_tileLift_eq_sum
#print axioms RicciVerification.HeisenbergTileLift.tileLift_eq_zero_of_not_mem_filledCut
#print axioms RicciVerification.HeisenbergTileLift.measurable_tileLift
#print axioms RicciVerification.HeisenbergTileLift.integrable_unitTile_indicator_const
#print axioms RicciVerification.HeisenbergTileLift.integral_unitTile_indicator_const
#print axioms RicciVerification.HeisenbergTileLift.integrable_tileLift
#print axioms RicciVerification.HeisenbergTileLift.integrable_norm_tileLift
#print axioms RicciVerification.HeisenbergTileLift.integral_tileLift
#print axioms RicciVerification.HeisenbergTileLift.integral_norm_tileLift