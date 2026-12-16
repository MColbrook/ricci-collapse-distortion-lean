module

public import RicciVerification.L1CoherentStoppingHierarchy
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Actual ancestor chains and pointwise finest cells in a coherent region.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf and excluded from independent body review. The reviewer/author's earlier
participation includes the imported actual inner-cell hierarchy, phase/model
suppliers and source reviews/NY planning. The Root-authored finite stopping
labels are reused unchanged. Initial drafting is source-only; any authorized
focused check of THIS changed leaf with cached imports is separately receipted.
No ancestor rebuild, full-closure audit or Comparator claim is made.

pointCell uses the one ACTUAL innerLabel, not a second ancestor choice. Its
successor is exactly parentPoint, hence the constructed innerParent. If a
fine node has a strictly higher top, its parent's complete-child decision
must continue: stopping would give a label at the fine node's own level.
Every actual intermediate ancestor up to that top therefore lies in the
same label fiber. For any boundary point in the fine cell, the intermediate
cell is its actual innerLabel cell, contains the point, and lies within the
already proved outer word radius 5*16^level.

For an attained region root containing p, the finite set of levels whose
actual pointCell lies in that region is nonempty and is exactly an interval
from its constructed minimum to the top level. finestRegionLevel uses a
finite minimum, with a default only off the nonempty eligibility condition.
stoppingRadius is 16^that level, always positive. If the minimum is positive,
the literal Continue decision immediately below it fails, and that finer
pointCell becomes its own new root. Height zero, empty underlying sets
through the eligibility guards, and minimum zero are retained.

Continue is still an arbitrary explicit criterion. No angular stop cost,
model coherence hypothesis, charge ownership, corona, graph localization or
NY bound is supplied or assumed by this leaf.

Canonical finite minimum and finite-set membership APIs retain Mario
Carneiro's 2018 Apache 2.0 notice in Mathlib/Data/Finset/Max.lean. Product,
subtype proof irrelevance, finite filters and natural induction/arithmetic
retain their pinned Lean/Mathlib contributors and Apache 2.0 notices. No
canonical implementation is copied or modified; no custom axiom or global
instance is introduced.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1CoherentRegionAncestors
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
attribute [local instance] Classical.propDecidable

def pointCell (B : Finset (Point 2)) (j : ℕ) (p : Point 2) (hp : p∈B) : CellTag :=
  (j,(innerLabel B j ⟨p,hp⟩).val)

theorem pointCell_mem_nodes (B : Finset (Point 2)) (T j : ℕ)
    (p : Point 2) (hp : p∈B) (hj : j≤T) :
    pointCell B j p hp∈hierarchyNodes B T :=
  (mem_hierarchyNodes B T j _).mpr ⟨hj,(innerLabel B j ⟨p,hp⟩).property⟩

theorem pointCell_contains (B : Finset (Point 2)) (j : ℕ)
    (p : Point 2) (hp : p∈B) :
    p∈innerCluster B j (pointCell B j p hp).2 :=
  (mem_innerCluster B j _ p).mpr ⟨hp,rfl⟩

theorem pointCell_near (B : Finset (Point 2)) (j : ℕ)
    (p : Point 2) (hp : p∈B) :
    p∈leftWordBall (pointCell B j p hp).2 (5*innerRadius j) :=
  innerCluster_outer B j _ (pointCell_contains B j p hp)

/-- The actual label chain, with no independent ancestor map. -/
theorem pointCell_successor (B : Finset (Point 2)) (j : ℕ)
    (p : Point 2) (hp : p∈B) :
    pointCell B (j+1) p hp =
      (j+1,parentPoint B j (pointCell B j p hp).2) := by
  apply Prod.ext
  · rfl
  · change (innerParent B j (innerLabel B j ⟨p,hp⟩)).val =
      parentPoint B j (innerLabel B j ⟨p,hp⟩).val
    exact (parentPoint_eq B j _ (innerLabel B j ⟨p,hp⟩).property).symm

theorem nodeLabel_bounds (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag)
    (hv : v∈hierarchyNodes B T) :
    v.1≤(nodeLabel B T Continue v).1 ∧
      (nodeLabel B T Continue v).1≤T ∧
      (nodeLabel B T Continue v).2∈innerNet B (nodeLabel B T Continue v).1 ∧
      innerCluster B v.1 v.2⊆
        innerCluster B (nodeLabel B T Continue v).1 (nodeLabel B T Continue v).2 := by
  have hv' := (mem_hierarchyNodes B T v.1 v.2).mp hv
  have hp : v.2∈innerNet B (T-(T-v.1)) := by
    rw [Nat.sub_sub_self hv'.1]
    exact hv'.2
  have h := stoppingLabel_valid B T Continue (T-v.1) (Nat.sub_le _ _) v.2 hp
  simpa only [nodeLabel,Nat.sub_sub_self hv'.1] using h

/-- A higher top rules out the stopped branch at this actual child depth. -/
theorem nodeLabel_parent_of_above (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (j : ℕ) (p : Point 2)
    (top : CellTag) (hj : j<T)
    (he : nodeLabel B T Continue (j,p)=top) (habove : j<top.1) :
    nodeLabel B T Continue (j+1,parentPoint B j p)=top := by
  let d := T-(j+1)
  have hdepth : T-j=d+1 := by dsimp only [d];omega
  have hlevel : T-(d+1)=j := by dsimp only [d];omega
  have hrec :
      stoppingLabel B T Continue (d+1) p =
        if Continue j (parentPoint B j p)
          (stoppingLabel B T Continue d (parentPoint B j p))
        then stoppingLabel B T Continue d (parentPoint B j p) else (j,p) := by
    simpa only [hlevel] using
      complete_children_label B T Continue d (parentPoint B j p) p
        (by rw [hlevel])
  have he' : stoppingLabel B T Continue (d+1) p=top := by
    simpa only [nodeLabel,Prod.fst,Prod.snd,hdepth] using he
  by_cases hc : Continue j (parentPoint B j p)
      (stoppingLabel B T Continue d (parentPoint B j p))
  · rw [ite_eq_left hc] at hrec
    exact hrec.symm.trans he'
  · rw [ite_eq_right hc] at hrec
    have htop : (j,p)=top := hrec.symm.trans he'
    have hf := congrArg Prod.fst htop
    change j=top.1 at hf
    omega

theorem region_parent_of_above (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (j : ℕ) (p : Point 2)
    (top : CellTag) (hv : (j,p)∈coherentRegion B T Continue top)
    (habove : j<top.1) :
    (j+1,parentPoint B j p)∈coherentRegion B T Continue top := by
  obtain ⟨hvNode,he⟩ := Finset.mem_filter.mp hv
  have hv' := (mem_hierarchyNodes B T j p).mp hvNode
  have htop : top.1≤T := by
    have h := (nodeLabel_bounds B T Continue (j,p) hvNode).2.1
    simpa only [he] using h
  apply Finset.mem_filter.mpr
  exact ⟨(mem_hierarchyNodes B T (j+1) _).mpr
    ⟨by omega,parentPoint_mem B j p hv'.2⟩,
    nodeLabel_parent_of_above B T Continue j p top (by omega) he habove⟩

theorem pointCell_region_succ (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (j : ℕ) (p : Point 2) (hp : p∈B)
    (hv : pointCell B j p hp∈coherentRegion B T Continue top)
    (habove : j<top.1) :
    pointCell B (j+1) p hp∈coherentRegion B T Continue top := by
  rw [pointCell_successor]
  exact region_parent_of_above B T Continue j (pointCell B j p hp).2 top hv habove

theorem pointCell_region_between (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (j l : ℕ) (p : Point 2) (hp : p∈B)
    (hv : pointCell B j p hp∈coherentRegion B T Continue top)
    (hjl : j≤l) (hltop : l≤top.1) :
    pointCell B l p hp∈coherentRegion B T Continue top := by
  have hall : ∀l : ℕ,j≤l → l≤top.1 →
      pointCell B l p hp∈coherentRegion B T Continue top := by
    intro l hjl'
    induction l,hjl' using Nat.le_induction with
    | base => intro _;exact hv
    | succ l _hjl ih =>
        intro hl
        exact pointCell_region_succ B T Continue top l p hp
          (ih (by omega)) (by omega)
  exact hall l hjl hltop

theorem region_pointCell (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) (p : Point 2) (hp : p∈B)
    (hcell : p∈innerCluster B v.1 v.2) :
    pointCell B v.1 p hp∈coherentRegion B T Continue top := by
  obtain ⟨_hp',he⟩ := (mem_innerCluster B v.1 v.2 p).mp hcell
  have htag : pointCell B v.1 p hp=v := Prod.ext rfl he
  rw [htag]
  exact hv

/-- Every intermediate point-cell is in the same actual region, contains p,
and has the original 5-radius proximity bound. -/
theorem region_pointCell_between (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) (p : Point 2) (hp : p∈B)
    (hcell : p∈innerCluster B v.1 v.2) (l : ℕ)
    (hvl : v.1≤l) (hltop : l≤top.1) :
    pointCell B l p hp∈coherentRegion B T Continue top ∧
      p∈innerCluster B l (pointCell B l p hp).2 ∧
      p∈leftWordBall (pointCell B l p hp).2 (5*innerRadius l) :=
  ⟨pointCell_region_between B T Continue top v.1 l p hp
      (region_pointCell B T Continue top v hv p hp hcell) hvl hltop,
    pointCell_contains B l p hp,pointCell_near B l p hp⟩

/-- Arbitrary actual-node ancestors also contain the WHOLE fine cell. -/
theorem region_cell_ancestor (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) (l : ℕ)
    (hvl : v.1≤l) (hltop : l≤top.1) :
    ∃a : InnerVertex B l,(l,a.val)∈coherentRegion B T Continue top ∧
      innerCluster B v.1 v.2⊆innerCluster B l a.val := by
  have hvNode := (Finset.mem_filter.mp hv).1
  have hvNet := ((mem_hierarchyNodes B T v.1 v.2).mp hvNode).2
  let q : InnerVertex B v.1 := ⟨v.2,hvNet⟩
  obtain ⟨a,hsub⟩ := innerCluster_coarsens B hvl q
  have hp : v.2∈B := innerNet_subset B v.1 hvNet
  have hcenter : v.2∈innerCluster B v.1 v.2 := innerCluster_center B v.1 q
  have hcoarse := hsub hcenter
  obtain ⟨_hp',he⟩ := (mem_innerCluster B l a.val v.2).mp hcoarse
  have htag : pointCell B l v.2 hp=(l,a.val) := Prod.ext rfl he
  have hreg := (region_pointCell_between B T Continue top v hv v.2 hp hcenter l hvl hltop).1
  rw [htag] at hreg
  exact ⟨a,hreg,hsub⟩

def pointRegionLevels (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B) : Finset ℕ :=
  (Finset.range (top.1+1)).filter
    (fun j => pointCell B j p hp∈coherentRegion B T Continue top)

theorem mem_pointRegionLevels (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B) (j : ℕ) :
    j∈pointRegionLevels B T Continue top p hp ↔
      j≤top.1 ∧ pointCell B j p hp∈coherentRegion B T Continue top := by
  simp only [pointRegionLevels,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem pointRegionLevels_nonempty (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (p : Point 2) (hp : p∈B) (hcell : p∈innerCluster B top.1 top.2) :
    (pointRegionLevels B T Continue top p hp).Nonempty := by
  refine ⟨top.1,(mem_pointRegionLevels B T Continue top p hp top.1).mpr ⟨le_rfl,?_⟩⟩
  exact region_pointCell B T Continue top top
    (region_contains_root B T Continue top htop) p hp hcell

def finestRegionLevel (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B) : ℕ :=
  if h : (pointRegionLevels B T Continue top p hp).Nonempty
  then (pointRegionLevels B T Continue top p hp).min' h else 0

theorem finestRegionLevel_mem (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B)
    (hne : (pointRegionLevels B T Continue top p hp).Nonempty) :
    finestRegionLevel B T Continue top p hp∈pointRegionLevels B T Continue top p hp := by
  unfold finestRegionLevel
  rw [dite_eq_left hne]
  exact Finset.min'_mem _ hne

theorem finestRegionLevel_le (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B) (j : ℕ)
    (hj : j∈pointRegionLevels B T Continue top p hp) :
    finestRegionLevel B T Continue top p hp≤j := by
  have hne : (pointRegionLevels B T Continue top p hp).Nonempty := ⟨j,hj⟩
  unfold finestRegionLevel
  rw [dite_eq_left hne]
  exact Finset.min'_le _ j hj

/-- The nonempty actual point-region levels form one interval up to the top. -/
theorem pointCell_region_iff_above_finest (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B)
    (hne : (pointRegionLevels B T Continue top p hp).Nonempty) (j : ℕ) :
    pointCell B j p hp∈coherentRegion B T Continue top ↔
      finestRegionLevel B T Continue top p hp≤j ∧ j≤top.1 := by
  constructor
  · intro hj
    have hjNode := (Finset.mem_filter.mp hj).1
    have he := (Finset.mem_filter.mp hj).2
    have hbound := (nodeLabel_bounds B T Continue (pointCell B j p hp) hjNode).1
    have hjtop : j≤top.1 := by
      change j≤(nodeLabel B T Continue (pointCell B j p hp)).1 at hbound
      rw [he] at hbound
      exact hbound
    exact ⟨finestRegionLevel_le B T Continue top p hp j
      ((mem_pointRegionLevels B T Continue top p hp j).mpr ⟨hjtop,hj⟩),hjtop⟩
  · rintro ⟨hmin,hjtop⟩
    have hmem := finestRegionLevel_mem B T Continue top p hp hne
    have hreg := ((mem_pointRegionLevels B T Continue top p hp _).mp hmem).2
    exact pointCell_region_between B T Continue top
      (finestRegionLevel B T Continue top p hp) j p hp hreg hmin hjtop

theorem finestRegionLevel_geometry (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (p : Point 2) (hp : p∈B) (hcell : p∈innerCluster B top.1 top.2) :
    let j := finestRegionLevel B T Continue top p hp
    pointCell B j p hp∈coherentRegion B T Continue top ∧
      j≤top.1 ∧ p∈innerCluster B j (pointCell B j p hp).2 ∧
      p∈leftWordBall (pointCell B j p hp).2 (5*innerRadius j) ∧
      ∀l : ℕ,l<j → pointCell B l p hp∉coherentRegion B T Continue top := by
  have hne := pointRegionLevels_nonempty B T Continue top htop p hp hcell
  have hmem := finestRegionLevel_mem B T Continue top p hp hne
  have hspec := (mem_pointRegionLevels B T Continue top p hp _).mp hmem
  refine ⟨hspec.2,hspec.1,pointCell_contains B _ p hp,pointCell_near B _ p hp,?_⟩
  intro l hl hreg
  have h := (pointCell_region_iff_above_finest B T Continue top p hp hne l).mp hreg
  omega

def stoppingRadius (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B) : ℕ :=
  innerRadius (finestRegionLevel B T Continue top p hp)

theorem stoppingRadius_pos (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (p : Point 2) (hp : p∈B) :
    0 < stoppingRadius B T Continue top p hp :=
  innerRadius_pos _

theorem stoppingRadius_geometry (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (p : Point 2) (hp : p∈B) (hcell : p∈innerCluster B top.1 top.2) :
    ∃j : ℕ,∃a∈innerNet B j,(j,a)∈coherentRegion B T Continue top ∧
      j=finestRegionLevel B T Continue top p hp ∧
      stoppingRadius B T Continue top p hp=16^j ∧
      p∈innerCluster B j a ∧
      p∈leftWordBall a (5*stoppingRadius B T Continue top p hp) ∧
      ∀l : ℕ,l<j → pointCell B l p hp∉coherentRegion B T Continue top := by
  let j := finestRegionLevel B T Continue top p hp
  let a := (innerLabel B j ⟨p,hp⟩).val
  have hg := finestRegionLevel_geometry B T Continue top htop p hp hcell
  refine ⟨j,a,(innerLabel B j ⟨p,hp⟩).property,hg.1,rfl,rfl,
    hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2⟩

/-- A positive finest level gives the literal failed Continue decision immediately
below it; no angular or model interpretation of that criterion is asserted. -/
theorem continue_stops_below_finest (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (p : Point 2) (hp : p∈B) (hcell : p∈innerCluster B top.1 top.2)
    (hpos : 0 < finestRegionLevel B T Continue top p hp) :
    let j := finestRegionLevel B T Continue top p hp
    ¬Continue (j-1) (pointCell B j p hp).2 top ∧
      nodeLabel B T Continue (pointCell B (j-1) p hp)=pointCell B (j-1) p hp := by
  let j := finestRegionLevel B T Continue top p hp
  have hne := pointRegionLevels_nonempty B T Continue top htop p hp hcell
  have hg := finestRegionLevel_geometry B T Continue top htop p hp hcell
  have hreg : pointCell B j p hp∈coherentRegion B T Continue top := hg.1
  have hnreg : pointCell B (j-1) p hp∉coherentRegion B T Continue top :=
    hg.2.2.2.2 (j-1) (by dsimp only [j];omega)
  have hnode := (Finset.mem_filter.mp hreg).1
  have hlabel : nodeLabel B T Continue (pointCell B j p hp)=top :=
    (Finset.mem_filter.mp hreg).2
  have hjT : j≤T := ((mem_hierarchyNodes B T j _).mp hnode).1
  have hjpos : 0 < j := hpos
  have hprev : j-1+1=j := by omega
  let d := T-j
  have hlevel : T-(d+1)=j-1 := by dsimp only [d];omega
  have hdepth : T-(j-1)=d+1 := by dsimp only [d];omega
  have hparent : parentPoint B (j-1) (pointCell B (j-1) p hp).2 =
      (pointCell B j p hp).2 := by
    have he := pointCell_successor B (j-1) p hp
    rw [hprev] at he
    exact (congrArg Prod.snd he).symm
  have hrec :
      nodeLabel B T Continue (pointCell B (j-1) p hp)=
        if Continue (j-1) (pointCell B j p hp).2 top
        then top else pointCell B (j-1) p hp := by
    have he := complete_children_label B T Continue d (pointCell B j p hp).2
      (pointCell B (j-1) p hp).2 (by rw [hlevel];exact hparent)
    have hl : stoppingLabel B T Continue d (pointCell B j p hp).2=top := hlabel
    rw [hlevel,hl] at he
    simpa only [nodeLabel,pointCell,Prod.fst,Prod.snd,hdepth] using he
  have hstop : ¬Continue (j-1) (pointCell B j p hp).2 top := by
    intro hc
    have he := hrec
    rw [ite_eq_left hc] at he
    apply hnreg
    exact Finset.mem_filter.mpr
      ⟨pointCell_mem_nodes B T (j-1) p hp (by omega),he⟩
  exact ⟨hstop,by rw [hrec,ite_eq_right hstop]⟩

end
end RicciVerification.L1CoherentRegionAncestors
end

#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_mem_nodes
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_contains
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_near
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_successor
#print axioms RicciVerification.L1CoherentRegionAncestors.nodeLabel_bounds
#print axioms RicciVerification.L1CoherentRegionAncestors.nodeLabel_parent_of_above
#print axioms RicciVerification.L1CoherentRegionAncestors.region_parent_of_above
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_region_succ
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_region_between
#print axioms RicciVerification.L1CoherentRegionAncestors.region_pointCell
#print axioms RicciVerification.L1CoherentRegionAncestors.region_pointCell_between
#print axioms RicciVerification.L1CoherentRegionAncestors.region_cell_ancestor
#print axioms RicciVerification.L1CoherentRegionAncestors.pointRegionLevels
#print axioms RicciVerification.L1CoherentRegionAncestors.mem_pointRegionLevels
#print axioms RicciVerification.L1CoherentRegionAncestors.pointRegionLevels_nonempty
#print axioms RicciVerification.L1CoherentRegionAncestors.finestRegionLevel
#print axioms RicciVerification.L1CoherentRegionAncestors.finestRegionLevel_mem
#print axioms RicciVerification.L1CoherentRegionAncestors.finestRegionLevel_le
#print axioms RicciVerification.L1CoherentRegionAncestors.pointCell_region_iff_above_finest
#print axioms RicciVerification.L1CoherentRegionAncestors.finestRegionLevel_geometry
#print axioms RicciVerification.L1CoherentRegionAncestors.stoppingRadius
#print axioms RicciVerification.L1CoherentRegionAncestors.stoppingRadius_pos
#print axioms RicciVerification.L1CoherentRegionAncestors.stoppingRadius_geometry
#print axioms RicciVerification.L1CoherentRegionAncestors.continue_stops_below_finest
