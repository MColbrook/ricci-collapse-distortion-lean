module

public import RicciVerification.GrushinWuGeometry

/-! The exact 49 unit I/L pieces of each printed Wu core.
Every finite integer claim reduces in the Lean kernel. The resulting pieces
are genuine R^3 segments with length one, straight or right angled, and
nonconsecutive pieces are disjoint. No native evaluator is trusted.
Associated thick child blocks and tube maps are separate obligations. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

/-- The three exact doubled-grid points of one of the 49 unit pieces. -/
def unitPoint (xs : List GridPoint) (j : Fin 49) (k : Fin 3) : GridPoint :=
  ((subdividedCore xs)[2*j.val+k.val]?).getD (0,0,0)

/-- A straight piece has its exact middle point at the midpoint. -/
def UnitStraight (xs : List GridPoint) (j : Fin 49) : Prop :=
  2*(unitPoint xs j 1).1=(unitPoint xs j 0).1+(unitPoint xs j 2).1 ∧
  2*(unitPoint xs j 1).2.1=(unitPoint xs j 0).2.1+(unitPoint xs j 2).2.1 ∧
  2*(unitPoint xs j 1).2.2=(unitPoint xs j 0).2.2+(unitPoint xs j 2).2.2

instance (xs : List GridPoint) (j : Fin 49) : Decidable (UnitStraight xs j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The exact integer dot product of the two consecutive half steps. -/
def gridTurnDot (a b c : GridPoint) : ℤ :=
  (b.1-a.1)*(c.1-b.1)+(b.2.1-a.2.1)*(c.2.1-b.2.1)+
    (b.2.2-a.2.2)*(c.2.2-b.2.2)

theorem source_unit_step_squared :
    (∀j : Fin 49,gridSquaredStep (unitPoint iCoreVertices j 0) (unitPoint iCoreVertices j 1)=1 ∧
      gridSquaredStep (unitPoint iCoreVertices j 1) (unitPoint iCoreVertices j 2)=1) ∧
    (∀j : Fin 49,gridSquaredStep (unitPoint lCoreVertices j 0) (unitPoint lCoreVertices j 1)=1 ∧
      gridSquaredStep (unitPoint lCoreVertices j 1) (unitPoint lCoreVertices j 2)=1) := by decide

theorem source_unit_shapes :
    (∀j : Fin 49,UnitStraight iCoreVertices j ∨
      gridTurnDot (unitPoint iCoreVertices j 0) (unitPoint iCoreVertices j 1) (unitPoint iCoreVertices j 2)=0) ∧
    (∀j : Fin 49,UnitStraight lCoreVertices j ∨
      gridTurnDot (unitPoint lCoreVertices j 0) (unitPoint lCoreVertices j 1) (unitPoint lCoreVertices j 2)=0) := by decide

/-- The first/last pieces are I pieces, and the I core has another I piece. -/
theorem source_unit_endpoint_kinds :
    UnitStraight iCoreVertices 0 ∧ UnitStraight iCoreVertices 48 ∧
      (∃j : Fin 49,j≠0 ∧ j≠48 ∧ UnitStraight iCoreVertices j) ∧
    UnitStraight lCoreVertices 0 ∧ UnitStraight lCoreVertices 48 := by decide

private theorem core_half_dist {a b : GridPoint} (h : gridSquaredStep a b=1) :
    dist (corePoint a) (corePoint b)=1/2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ)≤1/2)).mp
  rw [corePoint_dist_sq,h]
  norm_num

/-- Each actual unit piece consists of two equal Euclidean half-length steps. -/
theorem unit_half_distances {xs : List GridPoint} {j : Fin 49}
    (h : gridSquaredStep (unitPoint xs j 0) (unitPoint xs j 1)=1 ∧
      gridSquaredStep (unitPoint xs j 1) (unitPoint xs j 2)=1) :
    dist (corePoint (unitPoint xs j 0)) (corePoint (unitPoint xs j 1))=1/2 ∧
      dist (corePoint (unitPoint xs j 1)) (corePoint (unitPoint xs j 2))=1/2 :=
  ⟨core_half_dist h.1,core_half_dist h.2⟩

/-- The exact grid dot product computes the actual Euclidean turn. -/
theorem corePoint_turn_inner (a b c : GridPoint) :
    inner ℝ (corePoint b-corePoint a) (corePoint c-corePoint b)=(gridTurnDot a b c : ℝ)/4 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  norm_num [PiLp.sub_apply,corePoint,gridCoord,gridTurnDot]
  push_cast
  ring

/-- A straight exact grid triple is the genuine affine midpoint triple. -/
theorem unitStraight_midpoint {xs : List GridPoint} {j : Fin 49} (h : UnitStraight xs j) :
    corePoint (unitPoint xs j 1)=midpoint ℝ (corePoint (unitPoint xs j 0)) (corePoint (unitPoint xs j 2)) := by
  have h0 : (2 : ℝ)*((unitPoint xs j 1).1 : ℝ)=
      ((unitPoint xs j 0).1 : ℝ)+((unitPoint xs j 2).1 : ℝ) := by exact_mod_cast h.1
  have h1 : (2 : ℝ)*((unitPoint xs j 1).2.1 : ℝ)=
      ((unitPoint xs j 0).2.1 : ℝ)+((unitPoint xs j 2).2.1 : ℝ) := by exact_mod_cast h.2.1
  have h2 : (2 : ℝ)*((unitPoint xs j 1).2.2 : ℝ)=
      ((unitPoint xs j 0).2.2 : ℝ)+((unitPoint xs j 2).2.2 : ℝ) := by exact_mod_cast h.2.2
  ext k
  fin_cases k <;>
    norm_num [corePoint,gridCoord,midpoint,invOf_eq_inv,AffineMap.lineMap_apply,
      PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply] <;> linarith

/-- Every actual piece is straight or has a genuine right-angle turn. -/
theorem unit_shape_actual {xs : List GridPoint} {j : Fin 49}
    (h : UnitStraight xs j ∨
      gridTurnDot (unitPoint xs j 0) (unitPoint xs j 1) (unitPoint xs j 2)=0) :
    corePoint (unitPoint xs j 1)=midpoint ℝ (corePoint (unitPoint xs j 0)) (corePoint (unitPoint xs j 2)) ∨
      inner ℝ (corePoint (unitPoint xs j 1)-corePoint (unitPoint xs j 0))
        (corePoint (unitPoint xs j 2)-corePoint (unitPoint xs j 1))=0 := by
  rcases h with h | h
  · exact Or.inl (unitStraight_midpoint h)
  · right
    rw [corePoint_turn_inner,h]
    norm_num

/-- The actual closed unit arc, with its possible source corner retained. -/
def unitArc (xs : List GridPoint) (j : Fin 49) : Set (EuclideanSpace ℝ (Fin 3)) :=
  segment ℝ (corePoint (unitPoint xs j 0)) (corePoint (unitPoint xs j 1)) ∪
    segment ℝ (corePoint (unitPoint xs j 1)) (corePoint (unitPoint xs j 2))

def UnitBoxesSeparated (xs : List GridPoint) (i j : Fin 49) : Prop :=
  GridBoxesSeparated (unitPoint xs i 0) (unitPoint xs i 1) (unitPoint xs j 0) (unitPoint xs j 1) ∧
  GridBoxesSeparated (unitPoint xs i 0) (unitPoint xs i 1) (unitPoint xs j 1) (unitPoint xs j 2) ∧
  GridBoxesSeparated (unitPoint xs i 1) (unitPoint xs i 2) (unitPoint xs j 0) (unitPoint xs j 1) ∧
  GridBoxesSeparated (unitPoint xs i 1) (unitPoint xs i 2) (unitPoint xs j 1) (unitPoint xs j 2)

instance (xs : List GridPoint) (i j : Fin 49) : Decidable (UnitBoxesSeparated xs i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem source_unit_box_gaps :
    (∀i j : Fin 49,i.val+1<j.val → UnitBoxesSeparated iCoreVertices i j) ∧
    (∀i j : Fin 49,i.val+1<j.val → UnitBoxesSeparated lCoreVertices i j) := by decide

/-- The kernel-checked integer gaps give genuine disjoint actual unit arcs. -/
theorem unit_arcs_disjoint_of_boxes {xs : List GridPoint} {i j : Fin 49}
    (h : UnitBoxesSeparated xs i j) : Disjoint (unitArc xs i) (unitArc xs j) := by
  apply disjoint_union_left.2
  constructor
  · exact disjoint_union_right.2 ⟨core_segments_disjoint_of_boxes h.1,
      core_segments_disjoint_of_boxes h.2.1⟩
  · exact disjoint_union_right.2 ⟨core_segments_disjoint_of_boxes h.2.2.1,
      core_segments_disjoint_of_boxes h.2.2.2⟩

/-- All 49 genuine source unit pieces have length one and the required shape. -/
theorem iCore_unit_piece (j : Fin 49) :
    dist (corePoint (unitPoint iCoreVertices j 0)) (corePoint (unitPoint iCoreVertices j 1))+
      dist (corePoint (unitPoint iCoreVertices j 1)) (corePoint (unitPoint iCoreVertices j 2))=1 ∧
    (corePoint (unitPoint iCoreVertices j 1)=midpoint ℝ (corePoint (unitPoint iCoreVertices j 0))
      (corePoint (unitPoint iCoreVertices j 2)) ∨
      inner ℝ (corePoint (unitPoint iCoreVertices j 1)-corePoint (unitPoint iCoreVertices j 0))
        (corePoint (unitPoint iCoreVertices j 2)-corePoint (unitPoint iCoreVertices j 1))=0) := by
  have hd := unit_half_distances (source_unit_step_squared.1 j)
  exact ⟨by rw [hd.1,hd.2]; norm_num,unit_shape_actual (source_unit_shapes.1 j)⟩

theorem lCore_unit_piece (j : Fin 49) :
    dist (corePoint (unitPoint lCoreVertices j 0)) (corePoint (unitPoint lCoreVertices j 1))+
      dist (corePoint (unitPoint lCoreVertices j 1)) (corePoint (unitPoint lCoreVertices j 2))=1 ∧
    (corePoint (unitPoint lCoreVertices j 1)=midpoint ℝ (corePoint (unitPoint lCoreVertices j 0))
      (corePoint (unitPoint lCoreVertices j 2)) ∨
      inner ℝ (corePoint (unitPoint lCoreVertices j 1)-corePoint (unitPoint lCoreVertices j 0))
        (corePoint (unitPoint lCoreVertices j 2)-corePoint (unitPoint lCoreVertices j 1))=0) := by
  have hd := unit_half_distances (source_unit_step_squared.2 j)
  exact ⟨by rw [hd.1,hd.2]; norm_num,unit_shape_actual (source_unit_shapes.2 j)⟩

end RicciVerification.Grushin.Wu
end
