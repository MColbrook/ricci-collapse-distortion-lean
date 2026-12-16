module

public import RicciVerification.LatticeBalls
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual ordered LEFT unit-lattice decomposition in real Heisenberg coordinates.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream lattice/continuum planning and is excluded from
independent complete-body reviews of this implementation. The author ran
no Lean, SSH, native checks, logs or Comparator.

The source operation and realification are the actual owned HeisenbergPoint
and Lattice.Point operations. Signed integer floors and their uniqueness
reuse pinned Mathlib Floor.Defs/Floor.Ring (Mario Carneiro and Kevin
Kappelmann) and Archimedean.Real.Basic (Mario Carneiro and Floris van Doorn),
with their original Apache2 attribution retained.

All ranks, including m=0, and all signed real coordinates are included.
No topology or measure instance on HeisenbergPoint is installed. No volume,
compactness, rational dilation or coherent dyadic nesting is asserted.
In particular, no equality between a finite integer coarse cell filled
by these unit tiles and a real dilated unit cube is claimed: central shear
requires a separate boundary-layer comparison for such an identification. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set
open scoped BigOperators

namespace RicciVerification.HeisenbergUnitTiles
noncomputable section

/-- The correction uses the integer LEFT x coordinate and the real
remainder y coordinate, in the source's nonsymmetric multiplication order. -/
def unitTileCentralDividend {m : ℕ} (g : HeisenbergPoint m) : ℝ :=
  g.z-∑ j,(Int.floor (g.x j) : ℝ)*
    (g.y j-(Int.floor (g.y j) : ℝ))

def latticeTileIndex {m : ℕ} (g : HeisenbergPoint m) : Lattice.Point m :=
  ⟨fun j => Int.floor (g.x j),
   fun j => Int.floor (g.y j),
   Int.floor (unitTileCentralDividend g)⟩

def realRemainder {m : ℕ} (g : HeisenbergPoint m) : HeisenbergPoint m :=
  ⟨fun j => g.x j-(Int.floor (g.x j) : ℝ),
   fun j => g.y j-(Int.floor (g.y j) : ℝ),
   unitTileCentralDividend g-(Int.floor (unitTileCentralDividend g) : ℝ)⟩

def IsUnitTileRemainder {m : ℕ} (c : HeisenbergPoint m) : Prop :=
  (∀j,0≤c.x j ∧ c.x j<1) ∧
    (∀j,0≤c.y j ∧ c.y j<1) ∧ 0≤c.z ∧ c.z<1

theorem sub_floor_unit_bounds (a : ℝ) :
    0≤a-(Int.floor a : ℝ) ∧ a-(Int.floor a : ℝ)<1 := by
  refine ⟨sub_nonneg.mpr (Int.floor_le a),?_⟩
  have h := Int.lt_floor_add_one a
  linarith only [h]

/-- Signed floor uniqueness, retaining the exact real remainder. -/
theorem floor_remainder_of_int_add_unit (a : ℝ) (n : ℤ) (c : ℝ)
    (hc : 0≤c ∧ c<1) (he : (n : ℝ)+c=a) :
    Int.floor a=n ∧ a-(Int.floor a : ℝ)=c := by
  have hf : Int.floor a=n := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith only [hc.1,hc.2,he]
  refine ⟨hf,?_⟩
  rw [hf]
  linarith only [he]

theorem realRemainder_isUnit {m : ℕ} (g : HeisenbergPoint m) :
    IsUnitTileRemainder (realRemainder g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    exact sub_floor_unit_bounds (g.x j)
  · intro j
    exact sub_floor_unit_bounds (g.y j)
  · exact (sub_floor_unit_bounds (unitTileCentralDividend g)).1
  · exact (sub_floor_unit_bounds (unitTileCentralDividend g)).2

/-- Actual ordered realification-times-remainder factorization. -/
theorem unit_tile_left_factorization {m : ℕ} (g : HeisenbergPoint m) :
    heisenbergMul (Lattice.realify (latticeTileIndex g)) (realRemainder g)=g := by
  apply HeisenbergPoint.ext
  · funext j
    change (Int.floor (g.x j) : ℝ)+
      (g.x j-(Int.floor (g.x j) : ℝ))=g.x j
    ring
  · funext j
    change (Int.floor (g.y j) : ℝ)+
      (g.y j-(Int.floor (g.y j) : ℝ))=g.y j
    ring
  · change
      (Int.floor (unitTileCentralDividend g) : ℝ)+
        (unitTileCentralDividend g-
          (Int.floor (unitTileCentralDividend g) : ℝ))+
        (∑ j,(Int.floor (g.x j) : ℝ)*
          (g.y j-(Int.floor (g.y j) : ℝ)))=g.z
    unfold unitTileCentralDividend
    ring

/-- Both factors are uniquely determined by the actual source product
and the half-open unit bounds, without a sign assumption on g or q. -/
theorem unit_tile_left_unique {m : ℕ}
    (g : HeisenbergPoint m) (q : Lattice.Point m) (c : HeisenbergPoint m)
    (hc : IsUnitTileRemainder c)
    (hp : heisenbergMul (Lattice.realify q) c=g) :
    latticeTileIndex g=q ∧ realRemainder g=c := by
  have hx (j : Fin m) :
      Int.floor (g.x j)=q.x j ∧
        g.x j-(Int.floor (g.x j) : ℝ)=c.x j := by
    have he := congrArg (fun h : HeisenbergPoint m => h.x j) hp
    change (q.x j : ℝ)+c.x j=g.x j at he
    exact floor_remainder_of_int_add_unit
      (g.x j) (q.x j) (c.x j) (hc.1 j) he
  have hy (j : Fin m) :
      Int.floor (g.y j)=q.y j ∧
        g.y j-(Int.floor (g.y j) : ℝ)=c.y j := by
    have he := congrArg (fun h : HeisenbergPoint m => h.y j) hp
    change (q.y j : ℝ)+c.y j=g.y j at he
    exact floor_remainder_of_int_add_unit
      (g.y j) (q.y j) (c.y j) (hc.2.1 j) he
  have hD : unitTileCentralDividend g=(q.z : ℝ)+c.z := by
    have he := congrArg (fun h : HeisenbergPoint m => h.z) hp
    change (q.z : ℝ)+c.z+(∑ j,(q.x j : ℝ)*c.y j)=g.z at he
    unfold unitTileCentralDividend
    simp_rw [fun j : Fin m => (hx j).1,fun j : Fin m => (hy j).2]
    linarith only [he]
  have hz :
      Int.floor (unitTileCentralDividend g)=q.z ∧
        unitTileCentralDividend g-
          (Int.floor (unitTileCentralDividend g) : ℝ)=c.z :=
    floor_remainder_of_int_add_unit
      (unitTileCentralDividend g) q.z c.z
      ⟨hc.2.2.1,hc.2.2.2⟩ hD.symm
  constructor
  · apply Lattice.Point.ext
    · funext j
      exact (hx j).1
    · funext j
      exact (hy j).1
    · exact hz.1
  · apply HeisenbergPoint.ext
    · funext j
      exact (hx j).2
    · funext j
      exact (hy j).2
    · exact hz.2

theorem exists_unique_unit_left_factorization {m : ℕ}
    (g : HeisenbergPoint m) :
    ∃! qc : Lattice.Point m × HeisenbergPoint m,
      IsUnitTileRemainder qc.2 ∧
        heisenbergMul (Lattice.realify qc.1) qc.2=g := by
  refine ⟨(latticeTileIndex g,realRemainder g),
    ⟨realRemainder_isUnit g,unit_tile_left_factorization g⟩,?_⟩
  rintro ⟨q,c⟩ ⟨hc,hp⟩
  have hu := unit_tile_left_unique g q c hc hp
  exact Prod.ext hu.1.symm hu.2.symm

/-- An algebraic equivalence only; no topology or measure transport is asserted. -/
def unitTileEquiv (m : ℕ) :
    HeisenbergPoint m ≃
      Lattice.Point m ×
        {c : HeisenbergPoint m // IsUnitTileRemainder c} where
  toFun g :=
    (latticeTileIndex g,⟨realRemainder g,realRemainder_isUnit g⟩)
  invFun qc := heisenbergMul (Lattice.realify qc.1) qc.2.val
  left_inv g := unit_tile_left_factorization g
  right_inv qc := by
    rcases qc with ⟨q,c⟩
    have hu := unit_tile_left_unique
      (heisenbergMul (Lattice.realify q) c.val)
      q c.val c.property rfl
    apply Prod.ext
    · exact hu.1
    · apply Subtype.ext
      exact hu.2

/-- The actual LEFT unit tile indexed by q. -/
def unitTile {m : ℕ} (q : Lattice.Point m) : Set (HeisenbergPoint m) :=
  {g | ∃c : HeisenbergPoint m,IsUnitTileRemainder c ∧
    heisenbergMul (Lattice.realify q) c=g}

theorem mem_unitTile_iff {m : ℕ} (q : Lattice.Point m)
    (g : HeisenbergPoint m) :
    g∈unitTile q ↔ latticeTileIndex g=q := by
  constructor
  · rintro ⟨c,hc,hp⟩
    exact (unit_tile_left_unique g q c hc hp).1
  · intro hq
    refine ⟨realRemainder g,realRemainder_isUnit g,?_⟩
    rw [←hq]
    exact unit_tile_left_factorization g

theorem mem_unitTile_self {m : ℕ} (g : HeisenbergPoint m) :
    g∈unitTile (latticeTileIndex g) :=
  ⟨realRemainder g,realRemainder_isUnit g,unit_tile_left_factorization g⟩

theorem unitTiles_cover (m : ℕ) :
    (⋃q : Lattice.Point m,unitTile q)=univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro g
  exact Set.mem_iUnion.mpr ⟨latticeTileIndex g,mem_unitTile_self g⟩

theorem unitTile_disjoint {m : ℕ} {q r : Lattice.Point m} (hqr : q≠r) :
    Disjoint (unitTile q) (unitTile r) := by
  apply Set.disjoint_left.mpr
  intro g hgq hgr
  exact hqr
    (((mem_unitTile_iff q g).mp hgq).symm.trans
      ((mem_unitTile_iff r g).mp hgr))

theorem unitTiles_pairwiseDisjoint (m : ℕ) :
    Pairwise (fun q r : Lattice.Point m => Disjoint (unitTile q) (unitTile r)) := by
  intro q r hqr
  exact unitTile_disjoint hqr

theorem exists_unique_unitTile {m : ℕ} (g : HeisenbergPoint m) :
    ∃!q : Lattice.Point m,g∈unitTile q := by
  refine ⟨latticeTileIndex g,mem_unitTile_self g,?_⟩
  intro q hq
  exact ((mem_unitTile_iff q g).mp hq).symm

end
end RicciVerification.HeisenbergUnitTiles

#print axioms RicciVerification.HeisenbergUnitTiles.unitTileCentralDividend
#print axioms RicciVerification.HeisenbergUnitTiles.latticeTileIndex
#print axioms RicciVerification.HeisenbergUnitTiles.realRemainder
#print axioms RicciVerification.HeisenbergUnitTiles.IsUnitTileRemainder
#print axioms RicciVerification.HeisenbergUnitTiles.sub_floor_unit_bounds
#print axioms RicciVerification.HeisenbergUnitTiles.floor_remainder_of_int_add_unit
#print axioms RicciVerification.HeisenbergUnitTiles.realRemainder_isUnit
#print axioms RicciVerification.HeisenbergUnitTiles.unit_tile_left_factorization
#print axioms RicciVerification.HeisenbergUnitTiles.unit_tile_left_unique
#print axioms RicciVerification.HeisenbergUnitTiles.exists_unique_unit_left_factorization
#print axioms RicciVerification.HeisenbergUnitTiles.unitTileEquiv
#print axioms RicciVerification.HeisenbergUnitTiles.unitTile
#print axioms RicciVerification.HeisenbergUnitTiles.mem_unitTile_iff
#print axioms RicciVerification.HeisenbergUnitTiles.mem_unitTile_self
#print axioms RicciVerification.HeisenbergUnitTiles.unitTiles_cover
#print axioms RicciVerification.HeisenbergUnitTiles.unitTile_disjoint
#print axioms RicciVerification.HeisenbergUnitTiles.unitTiles_pairwiseDisjoint
#print axioms RicciVerification.HeisenbergUnitTiles.exists_unique_unitTile