module

public import RicciVerification.GrushinCoreBounds

/-! Exact parent-frontier contacts of the four physical endpoint children.
Together with strict containment of all middle children, these identify
all contacts of the finite thick cores with the literal parent frontiers. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def firstChildBox : IntegerBox := ⟨![-6,-6,0],![6,6,14]⟩
def finalIChildBox : IntegerBox := ⟨![-6,-6,84],![6,6,98]⟩
def finalLChildBox : IntegerBox := ⟨![-6,35,43],![6,49,55]⟩
def firstChildFaceBox : IntegerBox := ⟨![-6,-6,0],![6,6,0]⟩
def finalIChildFaceBox : IntegerBox := ⟨![-6,-6,98],![6,6,98]⟩
def finalLChildFaceBox : IntegerBox := ⟨![-6,49,43],![6,49,55]⟩

theorem source_endpoint_child_boxes :
    (∀(a : Fin 2)(r : Fin 3),(iChildBox 0 a).lower r=firstChildBox.lower r ∧
      (iChildBox 0 a).upper r=firstChildBox.upper r) ∧
    (∀(a : Fin 2)(r : Fin 3),(lChildBox 0 a).lower r=firstChildBox.lower r ∧
      (lChildBox 0 a).upper r=firstChildBox.upper r) ∧
    (∀(a : Fin 2)(r : Fin 3),(iChildBox 48 a).lower r=finalIChildBox.lower r ∧
      (iChildBox 48 a).upper r=finalIChildBox.upper r) ∧
    (∀(a : Fin 2)(r : Fin 3),(lChildBox 48 a).lower r=finalLChildBox.lower r ∧
      (lChildBox 48 a).upper r=finalLChildBox.upper r) := by decide

private theorem actual_box_congr {a b : IntegerBox}
    (h : ∀r : Fin 3,a.lower r=b.lower r ∧ a.upper r=b.upper r) (d : ℝ) :
    scaledIntegerBox d a=scaledIntegerBox d b := by
  ext q
  simp only [scaledIntegerBox,Set.mem_setOf_eq]
  simp_rw [(h _).1,(h _).2]

private theorem forall_three_iff (P : Fin 3→Prop) : (∀r,P r) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ r
    fin_cases r <;> assumption

theorem iChildBlock_first_box : iChildBlock 0=scaledIntegerBox 14 firstChildBox := by
  rw [iChildBlock_eq_boxes,
    actual_box_congr (source_endpoint_child_boxes.1 0) 14,
    actual_box_congr (source_endpoint_child_boxes.1 1) 14,Set.union_self]

theorem lChildBlock_first_box : lChildBlock 0=scaledIntegerBox 14 firstChildBox := by
  rw [lChildBlock_eq_boxes,
    actual_box_congr (source_endpoint_child_boxes.2.1 0) 14,
    actual_box_congr (source_endpoint_child_boxes.2.1 1) 14,Set.union_self]

theorem iChildBlock_last_box : iChildBlock 48=scaledIntegerBox 14 finalIChildBox := by
  rw [iChildBlock_eq_boxes,
    actual_box_congr (source_endpoint_child_boxes.2.2.1 0) 14,
    actual_box_congr (source_endpoint_child_boxes.2.2.1 1) 14,Set.union_self]

theorem lChildBlock_last_box : lChildBlock 48=scaledIntegerBox 14 finalLChildBox := by
  rw [lChildBlock_eq_boxes,
    actual_box_congr (source_endpoint_child_boxes.2.2.2 0) 14,
    actual_box_congr (source_endpoint_child_boxes.2.2.2 1) 14,Set.union_self]

theorem mem_interior_actual_box {d : ℝ} {B : IntegerBox} {q : UnitSpace}
    (hq : q∈openScaledIntegerBox d B) : q∈interior (scaledIntegerBox d B) := by
  have hs : openScaledIntegerBox d B⊆scaledIntegerBox d B :=
    fun _ hx k => ⟨(hx k).1.le,(hx k).2.le⟩
  exact ((openScaledIntegerBox_isOpen d B).subset_interior_iff.2 hs) hq

theorem mem_frontier_of_coordinate_lower {S : Set UnitSpace} {q : UnitSpace} {a : ℝ} (k : Fin 3)
    (hS : ∀x∈S,a ≤ x k) (hq : q∈S) (he : q k=a) : q∈frontier S := by
  rw [frontier]
  refine ⟨subset_closure hq,?_⟩
  intro hi
  have hh := interior_mono (show S⊆(fun x : UnitSpace => x k) ⁻¹' Ici a from hS) hi
  have ho := (PiLp.isOpenMap_apply 2 (fun _ : Fin 3 => ℝ) k).interior_preimage_subset_preimage_interior hh
  change q k∈interior (Ici a) at ho
  rw [interior_Ici] at ho
  simpa only [he,Set.mem_Ioi,lt_self_iff_false] using ho

theorem mem_frontier_of_coordinate_upper {S : Set UnitSpace} {q : UnitSpace} {a : ℝ} (k : Fin 3)
    (hS : ∀x∈S,x k ≤ a) (hq : q∈S) (he : q k=a) : q∈frontier S := by
  rw [frontier]
  refine ⟨subset_closure hq,?_⟩
  intro hi
  have hh := interior_mono (show S⊆(fun x : UnitSpace => x k) ⁻¹' Iic a from hS) hi
  have ho := (PiLp.isOpenMap_apply 2 (fun _ : Fin 3 => ℝ) k).interior_preimage_subset_preimage_interior hh
  change q k∈interior (Iic a) at ho
  rw [interior_Iic] at ho
  simpa only [he,Set.mem_Iio,lt_self_iff_false] using ho

private theorem i_first_off_frontier {q : UnitSpace} (hq : q∈iChildBlock 0)
    (hn : q 2≠(0 : ℝ)) : q∈interior iBlock := by
  rw [iChildBlock_first_box] at hq
  have hstrict : q∈openScaledIntegerBox 14 iParentBox := by
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [firstChildBox] at h0 h1 h2
    have hnormal : 0<q 2 := lt_of_le_of_ne h2.1 (Ne.symm hn)
    intro r
    fin_cases r <;> dsimp only <;> norm_num [openScaledIntegerBox,iParentBox] <;>
      constructor <;> linarith
  rw [iBlock_eq_parentBox]
  exact mem_interior_actual_box hstrict

theorem iChildBlock_first_frontier :
    iChildBlock 0∩frontier iBlock=scaledIntegerBox 14 firstChildFaceBox := by
  ext q
  constructor
  · rintro ⟨hq,hfront⟩
    have he : q 2=(0 : ℝ) := by
      by_contra hn
      exact Set.disjoint_left.1 disjoint_interior_frontier (i_first_off_frontier hq hn) hfront
    rw [iChildBlock_first_box] at hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [firstChildBox] at h0 h1 h2
    intro r
    fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,firstChildFaceBox] <;> constructor <;> linarith
  · intro hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [firstChildFaceBox] at h0 h1 h2
    have hc : q∈iChildBlock 0 := by
      rw [iChildBlock_first_box]
      intro r
      fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,firstChildBox] <;> constructor <;> linarith
    refine ⟨hc,?_⟩
    apply mem_frontier_of_coordinate_lower (a:=0) 2 _ (iChildBlock_subset_parent 0 hc) (by linarith)
    intro x hx
    exact hx.2.2.1

private theorem l_first_off_frontier {q : UnitSpace} (hq : q∈lChildBlock 0)
    (hn : q 2≠(0 : ℝ)) : q∈interior lBlock := by
  rw [lChildBlock_first_box] at hq
  have hstrict : q∈openScaledIntegerBox 14 lParentBox0 := by
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [firstChildBox] at h0 h1 h2
    have hnormal : 0<q 2 := lt_of_le_of_ne h2.1 (Ne.symm hn)
    intro r
    fin_cases r <;> dsimp only <;> norm_num [openScaledIntegerBox,lParentBox0] <;>
      constructor <;> linarith
  rw [lBlock_eq_parentBoxes]
  exact interior_mono subset_union_left (mem_interior_actual_box hstrict)

theorem lChildBlock_first_frontier :
    lChildBlock 0∩frontier lBlock=scaledIntegerBox 14 firstChildFaceBox := by
  ext q
  constructor
  · rintro ⟨hq,hfront⟩
    have he : q 2=(0 : ℝ) := by
      by_contra hn
      exact Set.disjoint_left.1 disjoint_interior_frontier (l_first_off_frontier hq hn) hfront
    rw [lChildBlock_first_box] at hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [firstChildBox] at h0 h1 h2
    intro r
    fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,firstChildFaceBox] <;> constructor <;> linarith
  · intro hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [firstChildFaceBox] at h0 h1 h2
    have hc : q∈lChildBlock 0 := by
      rw [lChildBlock_first_box]
      intro r
      fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,firstChildBox] <;> constructor <;> linarith
    refine ⟨hc,?_⟩
    apply mem_frontier_of_coordinate_lower (a:=0) 2 _ (lChildBlock_subset_parent 0 hc) (by linarith)
    intro x hx
    rcases hx with hx | hx <;> linarith [hx.2.2.1]

private theorem i_last_off_frontier {q : UnitSpace} (hq : q∈iChildBlock 48)
    (hn : q 2≠(7 : ℝ)) : q∈interior iBlock := by
  rw [iChildBlock_last_box] at hq
  have hstrict : q∈openScaledIntegerBox 14 iParentBox := by
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [finalIChildBox] at h0 h1 h2
    have hnormal : q 2<7 := lt_of_le_of_ne h2.2 hn
    intro r
    fin_cases r <;> dsimp only <;> norm_num [openScaledIntegerBox,iParentBox] <;>
      constructor <;> linarith
  rw [iBlock_eq_parentBox]
  exact mem_interior_actual_box hstrict

theorem iChildBlock_last_frontier :
    iChildBlock 48∩frontier iBlock=scaledIntegerBox 14 finalIChildFaceBox := by
  ext q
  constructor
  · rintro ⟨hq,hfront⟩
    have he : q 2=(7 : ℝ) := by
      by_contra hn
      exact Set.disjoint_left.1 disjoint_interior_frontier (i_last_off_frontier hq hn) hfront
    rw [iChildBlock_last_box] at hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [finalIChildBox] at h0 h1 h2
    intro r
    fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,finalIChildFaceBox] <;> constructor <;> linarith
  · intro hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [finalIChildFaceBox] at h0 h1 h2
    have hc : q∈iChildBlock 48 := by
      rw [iChildBlock_last_box]
      intro r
      fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,finalIChildBox] <;> constructor <;> linarith
    refine ⟨hc,?_⟩
    apply mem_frontier_of_coordinate_upper (a:=7) 2 _ (iChildBlock_subset_parent 48 hc) (by linarith)
    intro x hx
    exact hx.2.2.2

private theorem l_last_off_frontier {q : UnitSpace} (hq : q∈lChildBlock 48)
    (hn : q 1≠(7/2 : ℝ)) : q∈interior lBlock := by
  rw [lChildBlock_last_box] at hq
  have hstrict : q∈openScaledIntegerBox 14 lParentBox1 := by
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [finalLChildBox] at h0 h1 h2
    have hnormal : q 1<7/2 := lt_of_le_of_ne h1.2 hn
    intro r
    fin_cases r <;> dsimp only <;> norm_num [openScaledIntegerBox,lParentBox1] <;>
      constructor <;> linarith
  rw [lBlock_eq_parentBoxes]
  exact interior_mono subset_union_right (mem_interior_actual_box hstrict)

theorem lChildBlock_last_frontier :
    lChildBlock 48∩frontier lBlock=scaledIntegerBox 14 finalLChildFaceBox := by
  ext q
  constructor
  · rintro ⟨hq,hfront⟩
    have he : q 1=(7/2 : ℝ) := by
      by_contra hn
      exact Set.disjoint_left.1 disjoint_interior_frontier (l_last_off_frontier hq hn) hfront
    rw [lChildBlock_last_box] at hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [finalLChildBox] at h0 h1 h2
    intro r
    fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,finalLChildFaceBox] <;> constructor <;> linarith
  · intro hq
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    norm_num [finalLChildFaceBox] at h0 h1 h2
    have hc : q∈lChildBlock 48 := by
      rw [lChildBlock_last_box]
      intro r
      fin_cases r <;> dsimp only <;> norm_num [scaledIntegerBox,finalLChildBox] <;> constructor <;> linarith
    refine ⟨hc,?_⟩
    apply mem_frontier_of_coordinate_upper (a:=7/2) 1 _ (lChildBlock_subset_parent 48 hc) (by linarith)
    intro x hx
    rcases hx with hx | hx <;> linarith [hx.2.1.2]

theorem iThickCore_subset_parent : iThickCore⊆iBlock := by
  exact Set.iUnion_subset (fun j => iChildBlock_subset_parent j)

/-- The only contacts of the complete actual thick core with its parent frontier
are its two prescribed whole endpoint squares. -/
theorem iThickCore_parent_frontier :
    iThickCore∩frontier iBlock=
      scaledIntegerBox 14 firstChildFaceBox∪scaledIntegerBox 14 finalIChildFaceBox := by
  ext q
  constructor
  · rintro ⟨hq,hfront⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hq
    by_cases h0 : j=0
    · subst j
      exact Or.inl ((Set.ext_iff.1 iChildBlock_first_frontier q).mp ⟨hj,hfront⟩)
    · by_cases hlast : j=48
      · subst j
        exact Or.inr ((Set.ext_iff.1 iChildBlock_last_frontier q).mp ⟨hj,hfront⟩)
      · have hj0 : 0<j.val := by
          have hn : j.val≠0 := by intro he; exact h0 (Fin.ext he)
          omega
        have hjlast : j.val<48 := by
          have hn : j.val≠48 := by intro he; exact hlast (Fin.ext he)
          omega
        exact (Set.disjoint_left.1 disjoint_interior_frontier
          (iChildBlock_subset_interior j hj0 hjlast hj) hfront).elim
  · intro hq
    rcases hq with hq | hq
    · have h := (Set.ext_iff.1 iChildBlock_first_frontier q).mpr hq
      exact ⟨Set.mem_iUnion.2 ⟨0,h.1⟩,h.2⟩
    · have h := (Set.ext_iff.1 iChildBlock_last_frontier q).mpr hq
      exact ⟨Set.mem_iUnion.2 ⟨48,h.1⟩,h.2⟩

theorem lThickCore_subset_parent : lThickCore⊆lBlock := by
  exact Set.iUnion_subset (fun j => lChildBlock_subset_parent j)

/-- The only contacts of the complete actual thick core with its parent frontier
are its two prescribed whole endpoint squares. -/
theorem lThickCore_parent_frontier :
    lThickCore∩frontier lBlock=
      scaledIntegerBox 14 firstChildFaceBox∪scaledIntegerBox 14 finalLChildFaceBox := by
  ext q
  constructor
  · rintro ⟨hq,hfront⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hq
    by_cases h0 : j=0
    · subst j
      exact Or.inl ((Set.ext_iff.1 lChildBlock_first_frontier q).mp ⟨hj,hfront⟩)
    · by_cases hlast : j=48
      · subst j
        exact Or.inr ((Set.ext_iff.1 lChildBlock_last_frontier q).mp ⟨hj,hfront⟩)
      · have hj0 : 0<j.val := by
          have hn : j.val≠0 := by intro he; exact h0 (Fin.ext he)
          omega
        have hjlast : j.val<48 := by
          have hn : j.val≠48 := by intro he; exact hlast (Fin.ext he)
          omega
        exact (Set.disjoint_left.1 disjoint_interior_frontier
          (lChildBlock_subset_interior j hj0 hjlast hj) hfront).elim
  · intro hq
    rcases hq with hq | hq
    · have h := (Set.ext_iff.1 lChildBlock_first_frontier q).mpr hq
      exact ⟨Set.mem_iUnion.2 ⟨0,h.1⟩,h.2⟩
    · have h := (Set.ext_iff.1 lChildBlock_last_frontier q).mpr hq
      exact ⟨Set.mem_iUnion.2 ⟨48,h.1⟩,h.2⟩

end RicciVerification.Grushin.Wu
end
