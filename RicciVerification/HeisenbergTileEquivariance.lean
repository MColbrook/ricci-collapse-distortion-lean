module

public import RicciVerification.HeisenbergFilledCuts

/-! Exact LEFT lattice equivariance of the actual half-open unit tiles.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream real unit tiles, coordinate measure, fillings and
continuum planning, and is excluded from independent complete-body reviews
of this implementation. The author ran no Lean, SSH, native checks, logs
or Comparator.

Index/remainder equivariance is proved from the actual ordered unit
factorization and uniqueness. Realification, source associativity and the
lattice Group structure are the owned concrete suppliers. Canonical
equivalence images, finite maps and set images retain their original
Lean/Mathlib authors' Apache2 attribution, including Mario Carneiro,
Johannes Holzl and the original contributors.

All ranks, including zero, and all signed lattice anchors are included.
Translation is on the LEFT throughout. The index changes by a*q while the
actual unit remainder stays unchanged. No raw real-point Group/topology/
measure instance, coarse-box equality, CC identification, nesting,
compactness, propagation or classification is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set
namespace RicciVerification.HeisenbergTileEquivariance
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergUnitTiles HeisenbergUnitTileMeasure
open HeisenbergFilledCuts

theorem left_translate_index_remainder {m : ℕ}
    (a : Lattice.Point m) (g : HeisenbergPoint m) :
    latticeTileIndex (heisenbergMul (Lattice.realify a) g)=a*latticeTileIndex g ∧
      realRemainder (heisenbergMul (Lattice.realify a) g)=realRemainder g := by
  have hp :
      heisenbergMul (Lattice.realify (a*latticeTileIndex g)) (realRemainder g)=
        heisenbergMul (Lattice.realify a) g := by
    rw [Lattice.realify_mul,heisenbergMul_assoc,unit_tile_left_factorization]
  exact unit_tile_left_unique
    (heisenbergMul (Lattice.realify a) g) (a*latticeTileIndex g)
    (realRemainder g) (realRemainder_isUnit g) hp

theorem latticeTileIndex_left_realify {m : ℕ}
    (a : Lattice.Point m) (g : HeisenbergPoint m) :
    latticeTileIndex (heisenbergMul (Lattice.realify a) g)=a*latticeTileIndex g :=
  (left_translate_index_remainder a g).1

theorem realRemainder_left_realify {m : ℕ}
    (a : Lattice.Point m) (g : HeisenbergPoint m) :
    realRemainder (heisenbergMul (Lattice.realify a) g)=realRemainder g :=
  (left_translate_index_remainder a g).2

theorem unitTile_left_translate {m : ℕ} (a q : Lattice.Point m) :
    unitTile (a*q)=
      (fun g : HeisenbergPoint m => heisenbergMul (Lattice.realify a) g) '' unitTile q := by
  ext g
  constructor
  · rintro ⟨c,hc,hcg⟩
    refine ⟨heisenbergMul (Lattice.realify q) c,⟨c,hc,rfl⟩,?_⟩
    calc
      heisenbergMul (Lattice.realify a) (heisenbergMul (Lattice.realify q) c)=
          heisenbergMul (Lattice.realify (a*q)) c := by
        rw [Lattice.realify_mul,heisenbergMul_assoc]
      _=g := hcg
  · rintro ⟨h,⟨c,hc,hch⟩,hhg⟩
    refine ⟨c,hc,?_⟩
    calc
      heisenbergMul (Lattice.realify (a*q)) c=
          heisenbergMul (Lattice.realify a) (heisenbergMul (Lattice.realify q) c) := by
        rw [Lattice.realify_mul,heisenbergMul_assoc]
      _=heisenbergMul (Lattice.realify a) h := by rw [hch]
      _=g := hhg

theorem coordinateUnitTile_left_translate {m : ℕ} (a q : Lattice.Point m) :
    coordinateUnitTile (a*q)=
      coordinateLeftTranslation (pointEquiv m (Lattice.realify a)) '' coordinateUnitTile q := by
  unfold coordinateUnitTile
  rw [unitTile_left_translate,Set.image_image,Set.image_image]
  congr 1

theorem coordinateUnitTile_eq_leftTranslation_image {m : ℕ} (q : Lattice.Point m) :
    coordinateUnitTile q=
      coordinateLeftTranslation (pointEquiv m (Lattice.realify q)) '' coordinateUnitBox m :=
  coordinateUnitTile_eq_left_image q

theorem filledCut_map_mulLeft {m : ℕ} (a : Lattice.Point m)
    (A : Finset (Lattice.Point m)) :
    filledCut (A.map (Equiv.mulLeft a).toEmbedding)=
      coordinateLeftTranslation (pointEquiv m (Lattice.realify a)) '' filledCut A := by
  ext x
  constructor
  · intro hx
    simp only [filledCut,Set.mem_iUnion] at hx
    rcases hx with ⟨p,hp,hxp⟩
    rcases Finset.mem_map.mp hp with ⟨q,hq,hpq⟩
    change a*q=p at hpq
    rw [←hpq,coordinateUnitTile_left_translate a q] at hxp
    rcases hxp with ⟨y,hy,hxy⟩
    refine ⟨y,?_,hxy⟩
    simp only [filledCut,Set.mem_iUnion]
    exact ⟨q,hq,hy⟩
  · rintro ⟨y,hy,hxy⟩
    simp only [filledCut,Set.mem_iUnion] at hy ⊢
    rcases hy with ⟨q,hq,hyq⟩
    refine ⟨a*q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    rw [coordinateUnitTile_left_translate]
    exact ⟨y,hyq,hxy⟩

end
end RicciVerification.HeisenbergTileEquivariance

#print axioms RicciVerification.HeisenbergTileEquivariance.left_translate_index_remainder
#print axioms RicciVerification.HeisenbergTileEquivariance.latticeTileIndex_left_realify
#print axioms RicciVerification.HeisenbergTileEquivariance.realRemainder_left_realify
#print axioms RicciVerification.HeisenbergTileEquivariance.unitTile_left_translate
#print axioms RicciVerification.HeisenbergTileEquivariance.coordinateUnitTile_left_translate
#print axioms RicciVerification.HeisenbergTileEquivariance.coordinateUnitTile_eq_leftTranslation_image
#print axioms RicciVerification.HeisenbergTileEquivariance.filledCut_map_mulLeft