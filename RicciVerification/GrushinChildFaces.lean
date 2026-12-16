module

public import RicciVerification.GrushinChildBlocks

/-! Exact common entrance/exit faces of consecutive source child blocks.
Every finite integer condition is kernel reduced and then lifted through the
actual similarity-image rational box equality. Nonconsecutive disjointness
is already proved separately. No regular-neighbourhood/tube map is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def IntegerBox.inter (a b : IntegerBox) : IntegerBox where
  lower k := max (a.lower k) (b.lower k)
  upper k := min (a.upper k) (b.upper k)

theorem IntegerBox.actual_inter_subset (a b : IntegerBox) (d : ℝ) :
    scaledIntegerBox d a∩scaledIntegerBox d b⊆scaledIntegerBox d (a.inter b) := by
  rintro q ⟨ha,hb⟩ k
  dsimp only [IntegerBox.inter]
  constructor
  · rcases le_total (a.lower k) (b.lower k) with h | h
    · rw [max_eq_right h]
      exact (hb k).1
    · rw [max_eq_left h]
      exact (ha k).1
  · rcases le_total (a.upper k) (b.upper k) with h | h
    · rw [min_eq_left h]
      exact (ha k).2
    · rw [min_eq_right h]
      exact (hb k).2

/-- Integer component intersection certificates and whole-face coverage. -/
def CommonIntegerFace (A B : Fin 2→IntegerBox) (F : IntegerBox) : Prop :=
  (∀a b : Fin 2,(A a).Separated (B b) ∨ ((A a).inter (B b)).Subset F) ∧
  (∃a : Fin 2,F.Subset (A a)) ∧ (∃b : Fin 2,F.Subset (B b))

instance (A B : Fin 2→IntegerBox) (F : IntegerBox) : Decidable (CommonIntegerFace A B F) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop) ∧ (_ : Prop)))

private theorem box_pair_component_subset (A : Fin 2→IntegerBox) (d : ℝ) (k : Fin 2) :
    scaledIntegerBox d (A k)⊆scaledIntegerBox d (A 0)∪scaledIntegerBox d (A 1) := by
  fin_cases k
  · exact subset_union_left
  · exact subset_union_right

/-- Integer certificates prove equality of the entire actual common face. -/
theorem CommonIntegerFace.actual_inter_eq {A B : Fin 2→IntegerBox} {F : IntegerBox}
    (h : CommonIntegerFace A B F) {d : ℝ} (hd : 0<d) :
    (scaledIntegerBox d (A 0)∪scaledIntegerBox d (A 1))∩
      (scaledIntegerBox d (B 0)∪scaledIntegerBox d (B 1))=scaledIntegerBox d F := by
  have hpart : ∀a b : Fin 2,
      scaledIntegerBox d (A a)∩scaledIntegerBox d (B b)⊆scaledIntegerBox d F := by
    intro a b q hq
    rcases h.1 a b with hs | hi
    · exact (Set.disjoint_left.1 (IntegerBox.actual_disjoint hs hd) hq.1 hq.2).elim
    · exact IntegerBox.actual_subset hi hd (IntegerBox.actual_inter_subset _ _ _ hq)
  apply Set.Subset.antisymm
  · rintro q ⟨ha,hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hpart 0 0 ⟨ha,hb⟩
    · exact hpart 0 1 ⟨ha,hb⟩
    · exact hpart 1 0 ⟨ha,hb⟩
    · exact hpart 1 1 ⟨ha,hb⟩
  · intro q hq
    obtain ⟨a,ha⟩ := h.2.1
    obtain ⟨b,hb⟩ := h.2.2
    exact ⟨box_pair_component_subset A d a (IntegerBox.actual_subset ha hd hq),
      box_pair_component_subset B d b (IntegerBox.actual_subset hb hd hq)⟩

/-- The actual terminal square of one unit piece, with the printed radius 3/7. -/
def unitFaceBox (xs : List GridPoint) (j : Fin 49) : IntegerBox where
  lower r := 7*gridCoord (unitPoint xs j 2) r-
    if axisIndex (gridSub (unitPoint xs j 2) (unitPoint xs j 1))=r then 0 else 6
  upper r := 7*gridCoord (unitPoint xs j 2) r+
    if axisIndex (gridSub (unitPoint xs j 2) (unitPoint xs j 1))=r then 0 else 6

/-- The actual source tangent directions agree across each child interface. -/
theorem source_child_tangent_match :
    (∀j : Fin 48,gridSub (unitPoint iCoreVertices j.castSucc 2) (unitPoint iCoreVertices j.castSucc 1)=
      gridSub (unitPoint iCoreVertices j.succ 1) (unitPoint iCoreVertices j.succ 0)) ∧
    (∀j : Fin 48,gridSub (unitPoint lCoreVertices j.castSucc 2) (unitPoint lCoreVertices j.castSucc 1)=
      gridSub (unitPoint lCoreVertices j.succ 1) (unitPoint lCoreVertices j.succ 0)) := by decide

/-- Every consecutive child intersection is exactly the prescribed whole face. -/
theorem source_child_common_faces :
    (∀j : Fin 48,CommonIntegerFace (iChildBox j.castSucc) (iChildBox j.succ)
      (unitFaceBox iCoreVertices j.castSucc)) ∧
    (∀j : Fin 48,CommonIntegerFace (lChildBox j.castSucc) (lChildBox j.succ)
      (unitFaceBox lCoreVertices j.castSucc)) := by decide

theorem iChildBlock_adjacent_inter (j : Fin 48) :
    iChildBlock j.castSucc∩iChildBlock j.succ=
      scaledIntegerBox 14 (unitFaceBox iCoreVertices j.castSucc) := by
  rw [iChildBlock_eq_boxes,iChildBlock_eq_boxes]
  exact (source_child_common_faces.1 j).actual_inter_eq (by norm_num)

theorem lChildBlock_adjacent_inter (j : Fin 48) :
    lChildBlock j.castSucc∩lChildBlock j.succ=
      scaledIntegerBox 14 (unitFaceBox lCoreVertices j.castSucc) := by
  rw [lChildBlock_eq_boxes,lChildBlock_eq_boxes]
  exact (source_child_common_faces.2 j).actual_inter_eq (by norm_num)

/-- The genuine source endpoint is on its full terminal square face. -/
theorem unitFaceBox_contains_endpoint (xs : List GridPoint) (j : Fin 49) :
    corePoint (unitPoint xs j 2)∈scaledIntegerBox 14 (unitFaceBox xs j) := by
  intro r
  dsimp only [unitFaceBox]
  rw [corePoint_apply]
  split_ifs <;> push_cast <;> constructor <;> linarith

end RicciVerification.Grushin.Wu
end
