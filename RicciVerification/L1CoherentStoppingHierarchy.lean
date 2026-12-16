module

public import RicciVerification.L1NestedInnerCells
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Constructed coherent stopping labels on the ACTUAL finite inner hierarchy.

Author: primary Codex AI. Actual nested nets, near-priority parents and cells
are reused from the separately credited owned hierarchy suppliers. Canonical
finite sets, filters/images/unions, group points, natural recursion and
proof-producing arithmetic retain pinned Lean/Mathlib Apache 2.0 notices.

At a coarse parent, Continue(j,parent,top) is one decision shared by ALL its
children. If it holds they inherit the parent's current top; otherwise every
child becomes a new top. Numerical depth recursion is total, but validity is
proved only for actual nodes of the stated finite height. Constructed labels
are actual ancestors, contain the entire labelled cell, and are idempotent at
their roots. Regions are literal finite label fibers; they partition all
nodes and contain their own actual root. Complete-child inheritance/stopping
is proved, not a coherence/existence premise.

Continue remains an explicit PARAMETER for the later actual good-model and
angle criterion. No proof that a useful criterion has bounded stop cost is
asserted here. In particular this is not an assumed or completed geometric
corona decomposition, angular charge estimate, graph localization or NY bound.
Empty boundary sets, height zero and all original constructed cells remain.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1CoherentStoppingHierarchy
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells
attribute [local instance] Classical.propDecidable

abbrev CellTag := ℕ×Point 2

def parentPoint (B : Finset (Point 2)) (j : ℕ) (p : Point 2) : Point 2 :=
  if hp : p∈innerNet B j then (innerParent B j ⟨p,hp⟩).val else p

theorem parentPoint_eq (B : Finset (Point 2)) (j : ℕ) (p : Point 2)
    (hp : p∈innerNet B j) : parentPoint B j p=(innerParent B j ⟨p,hp⟩).val := by
  simp only [parentPoint,dif_pos hp]

theorem parentPoint_mem (B : Finset (Point 2)) (j : ℕ) (p : Point 2)
    (hp : p∈innerNet B j) : parentPoint B j p∈innerNet B (j+1) := by
  rw [parentPoint_eq B j p hp]
  exact (innerParent B j ⟨p,hp⟩).property

theorem cluster_parentPoint (B : Finset (Point 2)) (j : ℕ) (p : Point 2)
    (hp : p∈innerNet B j) :
    innerCluster B j p⊆innerCluster B (j+1) (parentPoint B j p) := by
  rw [parentPoint_eq B j p hp]
  exact innerCluster_parent_subset B j ⟨p,hp⟩

def stoppingLabel (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) : ℕ → Point 2 → CellTag
  | 0,p => (T,p)
  | d+1,p =>
      let j := T-(d+1)
      let q := parentPoint B j p
      let top := stoppingLabel B T Continue d q
      if Continue j q top then top else (j,p)

/-- Every label is an actual ancestor containing the ENTIRE original cell. -/
theorem stoppingLabel_valid (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (d : ℕ) (hd : d≤T)
    (p : Point 2) (hp : p∈innerNet B (T-d)) :
    T-d≤(stoppingLabel B T Continue d p).1 ∧
      (stoppingLabel B T Continue d p).1≤T ∧
      (stoppingLabel B T Continue d p).2∈innerNet B (stoppingLabel B T Continue d p).1 ∧
      innerCluster B (T-d) p⊆innerCluster B (stoppingLabel B T Continue d p).1
        (stoppingLabel B T Continue d p).2 := by
  induction d generalizing p with
  | zero =>
      simpa only [stoppingLabel,Nat.sub_zero] using
        (show T≤T ∧ T≤T ∧ p∈innerNet B T ∧ innerCluster B T p⊆innerCluster B T p from
          ⟨le_rfl,le_rfl,hp,Finset.Subset.refl _⟩)
  | succ d ih =>
      let j := T-(d+1)
      let q := parentPoint B j p
      have hj : j+1=T-d := by dsimp only [j];omega
      have hq : q∈innerNet B (T-d) := by
        rw [←hj]
        exact parentPoint_mem B j p hp
      have hv := ih (by omega) q hq
      have hcell : innerCluster B j p⊆innerCluster B (T-d) q := by
        rw [←hj]
        exact cluster_parentPoint B j p hp
      by_cases hc : Continue j q (stoppingLabel B T Continue d q)
      · simp only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint B j p=q from rfl,hc,ite_true]
        exact ⟨(show j≤T-d by omega).trans hv.1,hv.2.1,hv.2.2.1,hcell.trans hv.2.2.2⟩
      · simp only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint B j p=q from rfl,hc,ite_false]
        exact ⟨le_rfl,by dsimp only [j];omega,hp,Finset.Subset.refl _⟩

/-- A constructed top labels itself when reached at its actual depth. -/
theorem stoppingLabel_root_self (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (d : ℕ) (hd : d≤T)
    (p : Point 2) (hp : p∈innerNet B (T-d)) :
    stoppingLabel B T Continue (T-(stoppingLabel B T Continue d p).1)
      (stoppingLabel B T Continue d p).2=stoppingLabel B T Continue d p := by
  induction d generalizing p with
  | zero => simp only [stoppingLabel,Nat.sub_self]
  | succ d ih =>
      let j := T-(d+1)
      let q := parentPoint B j p
      have hj : j+1=T-d := by dsimp only [j];omega
      have hq : q∈innerNet B (T-d) := by
        rw [←hj]
        exact parentPoint_mem B j p hp
      have hv := ih (by omega) q hq
      by_cases hc : Continue j q (stoppingLabel B T Continue d q)
      · simpa only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint B j p=q from rfl,hc,ite_true] using hv
      · have he : T-j=d+1 := by dsimp only [j];omega
        simp only [stoppingLabel,show T-(d+1)=j from rfl,
          show parentPoint B j p=q from rfl,hc,ite_false,Prod.fst,Prod.snd,he]

/-- Every child of this parent uses the SAME decision and the SAME inherited top. -/
theorem complete_children_label (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (d : ℕ) (q p : Point 2)
    (hparent : parentPoint B (T-(d+1)) p=q) :
    stoppingLabel B T Continue (d+1) p=
      if Continue (T-(d+1)) q (stoppingLabel B T Continue d q)
      then stoppingLabel B T Continue d q else (T-(d+1),p) := by
  simp only [stoppingLabel,hparent]

/-- A fine node is a new top exactly when its parent's complete-child decision stops. -/
theorem new_root_iff_stopped (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (d : ℕ) (hd : d+1≤T)
    (p : Point 2) (hp : p∈innerNet B (T-(d+1))) :
    stoppingLabel B T Continue (d+1) p=(T-(d+1),p) ↔
      ¬Continue (T-(d+1)) (parentPoint B (T-(d+1)) p)
        (stoppingLabel B T Continue d (parentPoint B (T-(d+1)) p)) := by
  let j := T-(d+1)
  let q := parentPoint B j p
  have hj : j+1=T-d := by dsimp only [j];omega
  have hq : q∈innerNet B (T-d) := by
    rw [←hj]
    exact parentPoint_mem B j p hp
  have hv := stoppingLabel_valid B T Continue d (by omega) q hq
  rw [complete_children_label B T Continue d q p rfl]
  change (if Continue j q (stoppingLabel B T Continue d q)
    then stoppingLabel B T Continue d q else (j,p))=(j,p) ↔
      ¬Continue j q (stoppingLabel B T Continue d q)
  by_cases hc : Continue j q (stoppingLabel B T Continue d q)
  · rw [if_pos hc]
    constructor
    · intro he
      have hfst := congrArg Prod.fst he
      exfalso
      omega
    · intro h
      exact False.elim (h hc)
  · rw [if_neg hc]
    exact ⟨fun _ => hc,fun _ => rfl⟩

def hierarchyNodes (B : Finset (Point 2)) (T : ℕ) : Finset CellTag :=
  (Finset.range (T+1)).biUnion (fun j => (innerNet B j).image (fun p => (j,p)))

theorem mem_hierarchyNodes (B : Finset (Point 2)) (T j : ℕ) (p : Point 2) :
    (j,p)∈hierarchyNodes B T ↔ j≤T ∧ p∈innerNet B j := by
  simp [hierarchyNodes,Nat.lt_succ_iff]

def nodeLabel (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag) : CellTag :=
  stoppingLabel B T Continue (T-v.1) v.2

def coherentRegion (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) : Finset CellTag :=
  (hierarchyNodes B T).filter (fun v => nodeLabel B T Continue v=top)

theorem region_partition (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) :
    ((hierarchyNodes B T).image (nodeLabel B T Continue)).biUnion
      (coherentRegion B T Continue)=hierarchyNodes B T := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨top,_htop,hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hv).1
  · intro v hv
    exact Finset.mem_biUnion.mpr ⟨nodeLabel B T Continue v,
      Finset.mem_image_of_mem _ hv,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩

theorem region_pairwise_disjoint (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) :
    ((hierarchyNodes B T).image (nodeLabel B T Continue) : Set CellTag).PairwiseDisjoint
      (coherentRegion B T Continue) := by
  intro a _ha b _hb hab
  apply Finset.disjoint_left.mpr
  intro v hva hvb
  exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)

theorem region_contains_root (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue)) :
    top∈coherentRegion B T Continue top := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp htop
  have hv' := (mem_hierarchyNodes B T v.1 v.2).mp hv
  have hd : T-v.1≤T := Nat.sub_le _ _
  have hp : v.2∈innerNet B (T-(T-v.1)) := by
    rw [Nat.sub_sub_self hv'.1]
    exact hv'.2
  have hvalid := stoppingLabel_valid B T Continue (T-v.1) hd v.2 hp
  have hself := stoppingLabel_root_self B T Continue (T-v.1) hd v.2 hp
  apply Finset.mem_filter.mpr
  constructor
  · exact (mem_hierarchyNodes B T _ _).mpr ⟨hvalid.2.1,hvalid.2.2.1⟩
  · exact hself

theorem region_cell_subset_root (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) :
    innerCluster B v.1 v.2⊆innerCluster B top.1 top.2 := by
  obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
  have hv' := (mem_hierarchyNodes B T v.1 v.2).mp hv
  have hd : T-v.1≤T := Nat.sub_le _ _
  have hp : v.2∈innerNet B (T-(T-v.1)) := by
    rw [Nat.sub_sub_self hv'.1]
    exact hv'.2
  have hvalid := stoppingLabel_valid B T Continue (T-v.1) hd v.2 hp
  have hc := hvalid.2.2.2
  change innerCluster B (T-(T-v.1)) v.2⊆
    innerCluster B (nodeLabel B T Continue v).1 (nodeLabel B T Continue v).2 at hc
  rw [Nat.sub_sub_self hv'.1,he] at hc
  exact hc

end
end RicciVerification.L1CoherentStoppingHierarchy

#print axioms RicciVerification.L1CoherentStoppingHierarchy.CellTag
#print axioms RicciVerification.L1CoherentStoppingHierarchy.parentPoint
#print axioms RicciVerification.L1CoherentStoppingHierarchy.parentPoint_eq
#print axioms RicciVerification.L1CoherentStoppingHierarchy.parentPoint_mem
#print axioms RicciVerification.L1CoherentStoppingHierarchy.cluster_parentPoint
#print axioms RicciVerification.L1CoherentStoppingHierarchy.stoppingLabel
#print axioms RicciVerification.L1CoherentStoppingHierarchy.stoppingLabel_valid
#print axioms RicciVerification.L1CoherentStoppingHierarchy.stoppingLabel_root_self
#print axioms RicciVerification.L1CoherentStoppingHierarchy.complete_children_label
#print axioms RicciVerification.L1CoherentStoppingHierarchy.new_root_iff_stopped
#print axioms RicciVerification.L1CoherentStoppingHierarchy.hierarchyNodes
#print axioms RicciVerification.L1CoherentStoppingHierarchy.mem_hierarchyNodes
#print axioms RicciVerification.L1CoherentStoppingHierarchy.nodeLabel
#print axioms RicciVerification.L1CoherentStoppingHierarchy.coherentRegion
#print axioms RicciVerification.L1CoherentStoppingHierarchy.region_partition
#print axioms RicciVerification.L1CoherentStoppingHierarchy.region_pairwise_disjoint
#print axioms RicciVerification.L1CoherentStoppingHierarchy.region_contains_root
#print axioms RicciVerification.L1CoherentStoppingHierarchy.region_cell_subset_root
