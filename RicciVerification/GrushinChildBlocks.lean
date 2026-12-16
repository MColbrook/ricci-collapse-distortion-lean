module

public import RicciVerification.GrushinGridBoxes

/-! Genuine 49-child-block source geometry.
Every child is the actual 1/7 Euclidean similarity image of its I/L source
block. Exact rational box descriptions certify containment in the actual
parent and disjointness of all nonconsecutive child blocks.
A regular-neighbourhood/tube homeomorphism is not assumed or asserted. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

/-- A computable inverse candidate for the exact three-axis permutation. -/
def unitPermInvFun (xs : List GridPoint) (j : Fin 49) (r : Fin 3) : Fin 3 :=
  if unitPermFun xs j 0=r then 0 else if unitPermFun xs j 1=r then 1 else 2

theorem source_axis_inverses :
    (∀(j : Fin 49)(k : Fin 3),unitPermInvFun iCoreVertices j (unitPermFun iCoreVertices j k)=k ∧
      unitPermFun iCoreVertices j (unitPermInvFun iCoreVertices j k)=k) ∧
    (∀(j : Fin 49)(k : Fin 3),unitPermInvFun lCoreVertices j (unitPermFun lCoreVertices j k)=k ∧
      unitPermFun lCoreVertices j (unitPermInvFun lCoreVertices j k)=k) := by decide

def iUnitPermutation (j : Fin 49) : Fin 3≃Fin 3 where
  toFun := unitPermFun iCoreVertices j
  invFun := unitPermInvFun iCoreVertices j
  left_inv k := (source_axis_inverses.1 j k).1
  right_inv k := (source_axis_inverses.1 j k).2

def lUnitPermutation (j : Fin 49) : Fin 3≃Fin 3 where
  toFun := unitPermFun lCoreVertices j
  invFun := unitPermInvFun lCoreVertices j
  left_inv k := (source_axis_inverses.2 j k).1
  right_inv k := (source_axis_inverses.2 j k).2

/-- The actual I-core child map is a global Euclidean similarity, not a box surrogate. -/
def iChildMap (j : Fin 49) : UnitSpace→UnitSpace :=
  unitSimilarity (unitPoint iCoreVertices j 0)
    (signedAxisIsometry (iUnitPermutation j) (unitNeg iCoreVertices j))

def lChildMap (j : Fin 49) : UnitSpace→UnitSpace :=
  unitSimilarity (unitPoint lCoreVertices j 0)
    (signedAxisIsometry (lUnitPermutation j) (unitNeg lCoreVertices j))

/-- Each child uses exactly its certified straight or right-angle source block. -/
def iChildBlock (j : Fin 49) : Set UnitSpace :=
  iChildMap j '' (if UnitStraight iCoreVertices j then iBlock else lBlock)

def lChildBlock (j : Fin 49) : Set UnitSpace :=
  lChildMap j '' (if UnitStraight lCoreVertices j then iBlock else lBlock)

/-- Two component boxes; the two coincide for a straight child. -/
def iChildBox (j : Fin 49) (k : Fin 2) : IntegerBox :=
  transformedSourceBox (unitPoint iCoreVertices j 0) (iUnitPermutation j) (unitNeg iCoreVertices j)
    (if UnitStraight iCoreVertices j then iSourceBox else if k=0 then lSourceBox0 else lSourceBox1)

def lChildBox (j : Fin 49) (k : Fin 2) : IntegerBox :=
  transformedSourceBox (unitPoint lCoreVertices j 0) (lUnitPermutation j) (unitNeg lCoreVertices j)
    (if UnitStraight lCoreVertices j then iSourceBox else if k=0 then lSourceBox0 else lSourceBox1)

theorem iChildBlock_eq_boxes (j : Fin 49) :
    iChildBlock j=scaledIntegerBox 14 (iChildBox j 0)∪scaledIntegerBox 14 (iChildBox j 1) := by
  by_cases h : UnitStraight iCoreVertices j
  · simp [iChildBlock,iChildMap,iChildBox,h,iBlock_eq_scaledIntegerBox,unitSimilarity_image_box]
  · simp [iChildBlock,iChildMap,iChildBox,h,lBlock_eq_scaledIntegerBoxes,
      Set.image_union,unitSimilarity_image_box]

theorem lChildBlock_eq_boxes (j : Fin 49) :
    lChildBlock j=scaledIntegerBox 14 (lChildBox j 0)∪scaledIntegerBox 14 (lChildBox j 1) := by
  by_cases h : UnitStraight lCoreVertices j
  · simp [lChildBlock,lChildMap,lChildBox,h,iBlock_eq_scaledIntegerBox,unitSimilarity_image_box]
  · simp [lChildBlock,lChildMap,lChildBox,h,lBlock_eq_scaledIntegerBoxes,
      Set.image_union,unitSimilarity_image_box]

def iParentBox : IntegerBox := ⟨![-42,-42,0],![42,42,98]⟩
def lParentBox0 : IntegerBox := ⟨![-42,-42,0],![42,42,91]⟩
def lParentBox1 : IntegerBox := ⟨![-42,-42,7],![42,49,91]⟩

private theorem forall_unit_coord_iff (P : Fin 3→Prop) :
    (∀k,P k)↔P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ k
    fin_cases k <;> assumption

theorem iBlock_eq_parentBox : iBlock=scaledIntegerBox 14 iParentBox := by
  ext q
  norm_num [iBlock,scaledIntegerBox,iParentBox,forall_unit_coord_iff]

theorem lBlock_eq_parentBoxes :
    lBlock=scaledIntegerBox 14 lParentBox0∪scaledIntegerBox 14 lParentBox1 := by
  ext q
  norm_num [lBlock,scaledIntegerBox,lParentBox0,lParentBox1,forall_unit_coord_iff]

/-- Every integer component lies in an actual parent rectangular component. -/
theorem source_child_box_containment :
    (∀(j : Fin 49)(k : Fin 2),(iChildBox j k).Subset iParentBox) ∧
    (∀(j : Fin 49)(k : Fin 2),(lChildBox j k).Subset lParentBox0 ∨
      (lChildBox j k).Subset lParentBox1) := by decide

/-- Nonconsecutive actual child components have strict integer coordinate gaps. -/
theorem source_child_box_gaps :
    (∀i j : Fin 49,i.val+1<j.val → ∀a b : Fin 2,(iChildBox i a).Separated (iChildBox j b)) ∧
    (∀i j : Fin 49,i.val+1<j.val → ∀a b : Fin 2,(lChildBox i a).Separated (lChildBox j b)) := by decide

/-- The genuine source I-child similarities stay inside their literal parent. -/
theorem iChildBlock_subset_parent (j : Fin 49) : iChildBlock j⊆iBlock := by
  rw [iChildBlock_eq_boxes,iBlock_eq_parentBox]
  exact union_subset (IntegerBox.actual_subset (source_child_box_containment.1 j 0) (by norm_num))
    (IntegerBox.actual_subset (source_child_box_containment.1 j 1) (by norm_num))

/-- The genuine source L-child similarities stay inside their literal parent union. -/
theorem lChildBlock_subset_parent (j : Fin 49) : lChildBlock j⊆lBlock := by
  rw [lChildBlock_eq_boxes,lBlock_eq_parentBoxes]
  apply union_subset
  · rcases source_child_box_containment.2 j 0 with h | h
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_left
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_right
  · rcases source_child_box_containment.2 j 1 with h | h
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_left
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_right

theorem iChildBlock_nonadjacent_disjoint (i j : Fin 49) (hij : i.val+1<j.val) :
    Disjoint (iChildBlock i) (iChildBlock j) := by
  rw [iChildBlock_eq_boxes,iChildBlock_eq_boxes]
  exact disjoint_union_left.2 ⟨disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (source_child_box_gaps.1 i j hij 0 0) (by norm_num),
      IntegerBox.actual_disjoint (source_child_box_gaps.1 i j hij 0 1) (by norm_num)⟩,
    disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (source_child_box_gaps.1 i j hij 1 0) (by norm_num),
      IntegerBox.actual_disjoint (source_child_box_gaps.1 i j hij 1 1) (by norm_num)⟩⟩

theorem lChildBlock_nonadjacent_disjoint (i j : Fin 49) (hij : i.val+1<j.val) :
    Disjoint (lChildBlock i) (lChildBlock j) := by
  rw [lChildBlock_eq_boxes,lChildBlock_eq_boxes]
  exact disjoint_union_left.2 ⟨disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (source_child_box_gaps.2 i j hij 0 0) (by norm_num),
      IntegerBox.actual_disjoint (source_child_box_gaps.2 i j hij 0 1) (by norm_num)⟩,
    disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (source_child_box_gaps.2 i j hij 1 0) (by norm_num),
      IntegerBox.actual_disjoint (source_child_box_gaps.2 i j hij 1 1) (by norm_num)⟩⟩

theorem iChildMap_dist (j : Fin 49) (q q' : UnitSpace) :
    dist (iChildMap j q) (iChildMap j q')=dist q q'/7 := unitSimilarity_dist _ _ _ _

theorem lChildMap_dist (j : Fin 49) (q q' : UnitSpace) :
    dist (lChildMap j q) (lChildMap j q')=dist q q'/7 := unitSimilarity_dist _ _ _ _

end RicciVerification.Grushin.Wu
end
