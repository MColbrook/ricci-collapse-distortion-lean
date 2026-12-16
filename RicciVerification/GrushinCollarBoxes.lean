module

public import RicciVerification.GrushinWideBend
public import RicciVerification.GrushinChildContainment

/-! Exact enlarged physical child boxes at width25/8. The enlargement is
strictly below the miter height7/2 and preserves all actual common faces
and nonconsecutive gaps. These are geometric collar data, not an assumed
ambient or annulus extension. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def collarWidth : ℝ := 25/8

def collarISourceBox : IntegerBox := ⟨![-25,-25,0],![25,25,56]⟩
def collarLSourceBox0 : IntegerBox := ⟨![-25,-25,0],![25,25,53]⟩
def collarLSourceBox1 : IntegerBox := ⟨![-25,-25,3],![25,28,53]⟩
def transformedCollarBox (origin : GridPoint) (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (b : IntegerBox) : IntegerBox where
  lower r := 28*gridCoord origin r+
    if neg (p.symm r) then -b.upper (p.symm r) else b.lower (p.symm r)
  upper r := 28*gridCoord origin r+
    if neg (p.symm r) then -b.lower (p.symm r) else b.upper (p.symm r)

private theorem forall_collar_coord_iff (P : Fin 3→Prop) :
    (∀k,P k)↔P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ k
    fin_cases k <;> assumption

theorem wideIBlock_eq_collarBox :
    wideIBlock collarWidth=scaledIntegerBox 8 collarISourceBox := by
  ext q
  norm_num [wideIBlock,collarWidth,scaledIntegerBox,collarISourceBox,forall_collar_coord_iff]

theorem wideLBlock_eq_collarBoxes :
    wideLBlock collarWidth=scaledIntegerBox 8 collarLSourceBox0∪scaledIntegerBox 8 collarLSourceBox1 := by
  ext q
  norm_num [wideLBlock,WideLRectangle,collarWidth,scaledIntegerBox,collarLSourceBox0,
    collarLSourceBox1,forall_collar_coord_iff,and_or_left]
  tauto

theorem unitSimilarity_image_collar_box (origin : GridPoint) (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (b : IntegerBox) :
    unitSimilarity origin (signedAxisIsometry p neg) '' scaledIntegerBox 8 b=
      scaledIntegerBox 56 (transformedCollarBox origin p neg b) := by
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩ r
    obtain ⟨k,rfl⟩ := p.surjective r
    rw [unitSimilarity_apply_perm]
    have hk := hv k
    dsimp only [transformedCollarBox]
    simp only [p.symm_apply_apply]
    cases hn : neg k <;> simp only [hn,Bool.false_eq_true,ite_false,ite_true]
    all_goals push_cast
    all_goals constructor <;> linarith [hk.1,hk.2]
  · intro hq
    let H := unitSimilarityHomeomorph origin (signedAxisIsometry p neg)
    let v := H.symm q
    have hmap : unitSimilarity origin (signedAxisIsometry p neg) v=q := H.apply_symm_apply q
    refine ⟨v,?_,hmap⟩
    intro k
    have hk := hq (p k)
    have he := congrArg (fun z : UnitSpace => z (p k)) hmap
    rw [unitSimilarity_apply_perm] at he
    dsimp only [transformedCollarBox] at hk
    simp only [p.symm_apply_apply] at hk
    cases hn : neg k <;> simp only [hn,Bool.false_eq_true,ite_false,ite_true] at hk he
    all_goals push_cast at hk
    all_goals constructor <;> linarith [hk.1,hk.2]


def iCollarChild (j : Fin 49) : Set UnitSpace :=
  iChildMap j '' (if UnitStraight iCoreVertices j then wideIBlock collarWidth else wideLBlock collarWidth)
def lCollarChild (j : Fin 49) : Set UnitSpace :=
  lChildMap j '' (if UnitStraight lCoreVertices j then wideIBlock collarWidth else wideLBlock collarWidth)

def iCollarBox (j : Fin 49) (a : Fin 2) : IntegerBox :=
  transformedCollarBox (unitPoint iCoreVertices j 0) (iUnitPermutation j) (unitNeg iCoreVertices j)
    (if UnitStraight iCoreVertices j then collarISourceBox else if a=0 then collarLSourceBox0 else collarLSourceBox1)
def lCollarBox (j : Fin 49) (a : Fin 2) : IntegerBox :=
  transformedCollarBox (unitPoint lCoreVertices j 0) (lUnitPermutation j) (unitNeg lCoreVertices j)
    (if UnitStraight lCoreVertices j then collarISourceBox else if a=0 then collarLSourceBox0 else collarLSourceBox1)

theorem iCollarChild_eq_boxes (j : Fin 49) :
    iCollarChild j=scaledIntegerBox 56 (iCollarBox j 0)∪scaledIntegerBox 56 (iCollarBox j 1) := by
  by_cases h : UnitStraight iCoreVertices j
  · simp [iCollarChild,iChildMap,iCollarBox,h,wideIBlock_eq_collarBox,unitSimilarity_image_collar_box]
  · simp [iCollarChild,iChildMap,iCollarBox,h,wideLBlock_eq_collarBoxes,
      Set.image_union,unitSimilarity_image_collar_box]

theorem lCollarChild_eq_boxes (j : Fin 49) :
    lCollarChild j=scaledIntegerBox 56 (lCollarBox j 0)∪scaledIntegerBox 56 (lCollarBox j 1) := by
  by_cases h : UnitStraight lCoreVertices j
  · simp [lCollarChild,lChildMap,lCollarBox,h,wideIBlock_eq_collarBox,unitSimilarity_image_collar_box]
  · simp [lCollarChild,lChildMap,lCollarBox,h,wideLBlock_eq_collarBoxes,
      Set.image_union,unitSimilarity_image_collar_box]

def collarFaceBox (xs : List GridPoint) (j : Fin 49) : IntegerBox where
  lower r := 28*gridCoord (unitPoint xs j 2) r-
    if axisIndex (gridSub (unitPoint xs j 2) (unitPoint xs j 1))=r then 0 else 25
  upper r := 28*gridCoord (unitPoint xs j 2) r+
    if axisIndex (gridSub (unitPoint xs j 2) (unitPoint xs j 1))=r then 0 else 25

/-- The enlarged physical child components are still strictly separated. -/
theorem collar_child_box_gaps :
    (∀i j : Fin 49,i.val+1<j.val → ∀a b : Fin 2,(iCollarBox i a).Separated (iCollarBox j b)) ∧
    (∀i j : Fin 49,i.val+1<j.val → ∀a b : Fin 2,(lCollarBox i a).Separated (lCollarBox j b)) := by decide

/-- All full shared faces persist at the actual enlarged width. -/
theorem collar_child_common_faces :
    (∀j : Fin 48,CommonIntegerFace (iCollarBox j.castSucc) (iCollarBox j.succ)
      (collarFaceBox iCoreVertices j.castSucc)) ∧
    (∀j : Fin 48,CommonIntegerFace (lCollarBox j.castSucc) (lCollarBox j.succ)
      (collarFaceBox lCoreVertices j.castSucc)) := by decide

theorem iCollarChild_adjacent_inter (j : Fin 48) :
    iCollarChild j.castSucc∩iCollarChild j.succ=scaledIntegerBox 56 (collarFaceBox iCoreVertices j.castSucc) := by
  rw [iCollarChild_eq_boxes,iCollarChild_eq_boxes]
  exact (collar_child_common_faces.1 j).actual_inter_eq (by norm_num)

theorem lCollarChild_adjacent_inter (j : Fin 48) :
    lCollarChild j.castSucc∩lCollarChild j.succ=scaledIntegerBox 56 (collarFaceBox lCoreVertices j.castSucc) := by
  rw [lCollarChild_eq_boxes,lCollarChild_eq_boxes]
  exact (collar_child_common_faces.2 j).actual_inter_eq (by norm_num)

theorem iCollarChild_nonadjacent_disjoint (i j : Fin 49) (hij : i.val+1<j.val) :
    Disjoint (iCollarChild i) (iCollarChild j) := by
  rw [iCollarChild_eq_boxes,iCollarChild_eq_boxes]
  exact disjoint_union_left.2 ⟨disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (collar_child_box_gaps.1 i j hij 0 0) (by norm_num),
      IntegerBox.actual_disjoint (collar_child_box_gaps.1 i j hij 0 1) (by norm_num)⟩,
    disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (collar_child_box_gaps.1 i j hij 1 0) (by norm_num),
      IntegerBox.actual_disjoint (collar_child_box_gaps.1 i j hij 1 1) (by norm_num)⟩⟩

theorem lCollarChild_nonadjacent_disjoint (i j : Fin 49) (hij : i.val+1<j.val) :
    Disjoint (lCollarChild i) (lCollarChild j) := by
  rw [lCollarChild_eq_boxes,lCollarChild_eq_boxes]
  exact disjoint_union_left.2 ⟨disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (collar_child_box_gaps.2 i j hij 0 0) (by norm_num),
      IntegerBox.actual_disjoint (collar_child_box_gaps.2 i j hij 0 1) (by norm_num)⟩,
    disjoint_union_right.2
    ⟨IntegerBox.actual_disjoint (collar_child_box_gaps.2 i j hij 1 0) (by norm_num),
      IntegerBox.actual_disjoint (collar_child_box_gaps.2 i j hij 1 1) (by norm_num)⟩⟩

end RicciVerification.Grushin.Wu
end
