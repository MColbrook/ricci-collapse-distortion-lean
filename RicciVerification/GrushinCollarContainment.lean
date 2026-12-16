module

public import RicciVerification.GrushinTaperedPhysical

/-! Actual containment of the wider physical collars in the original source
I/L parents. Exact kernel-reduced integer boxes certify this, so the genuine
tapered ambient maps fix the entire complement and preserve each literal
source parent. No annular straightening is assumed. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def iCollarParentBox : IntegerBox := ⟨![-168,-168,0],![168,168,392]⟩
def lCollarParentBox0 : IntegerBox := ⟨![-168,-168,0],![168,168,364]⟩
def lCollarParentBox1 : IntegerBox := ⟨![-168,-168,28],![168,196,364]⟩

private theorem forall_collar_parent_coord (P : Fin 3→Prop) :
    (∀k,P k)↔P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ k
    fin_cases k <;> assumption

theorem iBlock_eq_collarParentBox : iBlock=scaledIntegerBox 56 iCollarParentBox := by
  ext q
  norm_num [iBlock,scaledIntegerBox,iCollarParentBox,forall_collar_parent_coord]
theorem lBlock_eq_collarParentBoxes :
    lBlock=scaledIntegerBox 56 lCollarParentBox0∪scaledIntegerBox 56 lCollarParentBox1 := by
  ext q
  norm_num [lBlock,scaledIntegerBox,lCollarParentBox0,lCollarParentBox1,forall_collar_parent_coord]

theorem collar_child_parent_containment :
    (∀(j : Fin 49)(a : Fin 2),(iCollarBox j a).Subset iCollarParentBox) ∧
    (∀(j : Fin 49)(a : Fin 2),(lCollarBox j a).Subset lCollarParentBox0 ∨
      (lCollarBox j a).Subset lCollarParentBox1) := by decide

theorem iCollarChild_subset_parent (j : Fin 49) : iCollarChild j⊆iBlock := by
  rw [iCollarChild_eq_boxes,iBlock_eq_collarParentBox]
  exact union_subset
    (IntegerBox.actual_subset (collar_child_parent_containment.1 j 0) (by norm_num))
    (IntegerBox.actual_subset (collar_child_parent_containment.1 j 1) (by norm_num))

theorem lCollarChild_subset_parent (j : Fin 49) : lCollarChild j⊆lBlock := by
  rw [lCollarChild_eq_boxes,lBlock_eq_collarParentBoxes]
  apply union_subset
  · rcases collar_child_parent_containment.2 j 0 with h | h
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_left
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_right
  · rcases collar_child_parent_containment.2 j 1 with h | h
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_left
    · exact (IntegerBox.actual_subset h (by norm_num)).trans subset_union_right

theorem iCollarCore_subset_parent : iCollarCore⊆iBlock := iUnion_subset iCollarChild_subset_parent
theorem lCollarCore_subset_parent : lCollarCore⊆lBlock := iUnion_subset lCollarChild_subset_parent

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

theorem iTaperedPhysicalAmbient_eq_outside_parent {q : UnitSpace} (hq : q∉iBlock) :
    iTaperedPhysicalAmbient hε hεi q=q :=
  iTaperedPhysicalAmbient_eq_outside hε hεi (fun h => hq (iCollarCore_subset_parent h))

theorem lTaperedPhysicalAmbient_eq_outside_parent {q : UnitSpace} (hq : q∉lBlock) :
    lTaperedPhysicalAmbient hε hεi q=q :=
  lTaperedPhysicalAmbient_eq_outside hε hεi (fun h => hq (lCollarCore_subset_parent h))

theorem iTaperedPhysicalAmbient_mem_parent_iff (q : UnitSpace) :
    iTaperedPhysicalAmbient hε hεi q∈iBlock ↔ q∈iBlock := by
  constructor
  · intro h
    by_contra hn
    rw [iTaperedPhysicalAmbient_eq_outside_parent hε hεi hn] at h
    exact hn h
  · intro h
    by_contra hn
    have he := (iTaperedPhysicalAmbient hε hεi).injective
      (iTaperedPhysicalAmbient_eq_outside_parent hε hεi hn)
    rw [he] at hn
    exact hn h

theorem lTaperedPhysicalAmbient_mem_parent_iff (q : UnitSpace) :
    lTaperedPhysicalAmbient hε hεi q∈lBlock ↔ q∈lBlock := by
  constructor
  · intro h
    by_contra hn
    rw [lTaperedPhysicalAmbient_eq_outside_parent hε hεi hn] at h
    exact hn h
  · intro h
    by_contra hn
    have he := (lTaperedPhysicalAmbient hε hεi).injective
      (lTaperedPhysicalAmbient_eq_outside_parent hε hεi hn)
    rw [he] at hn
    exact hn h

end RicciVerification.Grushin.Wu
end
