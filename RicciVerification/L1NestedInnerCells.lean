module

public import RicciVerification.L1NestedBoundaryNets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Constructed finite nested cells with actual inner word balls

Author: Codex AI source_inventory, exclusively authorized to author this NEW
source-only draft. The near-priority parent construction and constants follow
the Primary's explicit mathematical route. The author previously participated
in word/net, phase, classification and regular-cut research/reviews, and is
excluded from independent complete-body review of these new bodies. No Lean,
native command, SSH, log, project helper, kernel or Comparator was run by the
draft author. Primary checking and independent reviews are separate.

The actual Math-authored L1NestedBoundaryNets construction supplies centers
nestedNet B (4*j), separated at radius r_j=16^j, and its actual point covers.
We construct NEW parents: prefer the unique coarse center within word radius
8*r_j, otherwise choose the actual coarse cover within 4*r_(j+1).
Coarse separation excludes radius 2*r_(j+1)=32*r_j, whereas two near centers
have mutual radius at most 16*r_j, so this preference is well defined.

Labels are composed recursively from the actual B-to-first-net cover (radius
2), through THESE parents. Induction gives label radius at most 5*r_j since
5*r_j+4*16*r_j ≤ 5*16*r_j. If a coarse center a is within 2*r_j of b, the
fine label of b is within 7*r_j of a and the near-priority rule forces the
coarse label to be a. Therefore the constructed cell at level j contains
B intersect leftWordBall(a,r_j/8), and lies in leftWordBall(a,5*r_j).

At level zero the inner radius is literally 1/8=0 in the natural numbers;
its proof uses the actual empty-word characterization. Empty and singleton
B, all signed centers, every rank including rank zero, and finite height
zero are retained. No all-rank word reachability is assumed.
The finite cover, disjointness, parent inclusions and exact child unions
are derived from the constructed labels, not a coherence premise.

Finite-label partition arguments adapt the separately credited
mathematical_review-authored L1NestedBoundaryNets implementation. Actual
group words and maximal finite nets retain the existing owned attribution.
Canonical finite filters, dependent choice, group cancellation, finite unions,
natural powers/division and proof-producing arithmetic retain their pinned
Lean/Mathlib Apache2 notices and original contributors. No canonical source
is copied or modified.

These are finite cells in an arbitrary finite source subset B. No small
boundary, boundary-measure regularity, stopping graph, cut approximation,
corona decomposition, CC metric identification or NY conclusion is asserted.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1NestedInnerCells
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1NestedBoundaryNets
attribute [local instance] Classical.propDecidable

def innerRadius (j : ℕ) : ℕ := 16^j

theorem innerRadius_zero : innerRadius 0=1 := rfl

theorem innerRadius_succ (j : ℕ) :
    innerRadius (j+1)=16*innerRadius j := by
  unfold innerRadius
  rw [pow_succ]
  ring

theorem innerRadius_eq_dyadic (j : ℕ) :
    innerRadius j=2^(4*j) := by
  simpa only [innerRadius,show (2 : ℕ)^4=16 by norm_num] using
    (pow_mul (2 : ℕ) 4 j).symm

theorem innerRadius_succ_div_eight (j : ℕ) :
    innerRadius (j+1)/8=2*innerRadius j := by
  rw [innerRadius_succ]
  omega

theorem innerRadius_pos (j : ℕ) : 0 < innerRadius j := by
  unfold innerRadius
  positivity

def innerNet {m : ℕ} (B : Finset (Point m)) (j : ℕ) : Finset (Point m) :=
  nestedNet B (4*j)

theorem innerNet_subset {m : ℕ} (B : Finset (Point m)) (j : ℕ) :
    innerNet B j⊆B :=
  nestedNet_subset B (4*j)

theorem innerNet_antitone {m : ℕ} (B : Finset (Point m))
    {j l : ℕ} (hjl : j≤l) : innerNet B l⊆innerNet B j :=
  nestedNet_antitone B (Nat.mul_le_mul_left 4 hjl)

theorem innerNet_separated {m : ℕ} (B : Finset (Point m)) (j : ℕ) :
    WordSeparated (innerRadius j) (innerNet B j) := by
  rw [innerRadius_eq_dyadic]
  exact nestedNet_separated B (4*j)

theorem innerNet_empty (m j : ℕ) :
    innerNet (∅ : Finset (Point m)) j=∅ :=
  nestedNet_empty m (4*j)

theorem innerNet_singleton {m : ℕ} (x : Point m) (j : ℕ) :
    innerNet {x} j={x} :=
  nestedNet_singleton x (4*j)

abbrev InnerVertex {m : ℕ} (B : Finset (Point m)) (j : ℕ) :=
  {x : Point m // x∈innerNet B j}

/-- Actual inherited cover, with no independent choice of a new net. -/
theorem innerNet_cover {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (x : Point m) (hx : x∈B) :
    ∃a∈innerNet B j,a⁻¹*x∈wordBall m (4*innerRadius j) := by
  let a := netLabel B (4*j) ⟨x,hx⟩
  refine ⟨a.val,a.property,?_⟩
  have h := netLabel_wordBall B (4*j) ⟨x,hx⟩
  have hbound : coverRadius (4*j)≤4*innerRadius j := by
    have he := coverRadius_exact (4*j)
    rw [innerRadius_eq_dyadic]
    omega
  exact wordBall_mono hbound h

/-- Two candidates inside the near-parent radius must be the same center. -/
theorem innerNear_unique {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (p a b : Point m)
    (ha : a∈innerNet B (j+1)) (hb : b∈innerNet B (j+1))
    (hpa : a⁻¹*p∈wordBall m (8*innerRadius j))
    (hpb : b⁻¹*p∈wordBall m (8*innerRadius j)) : a=b := by
  by_contra hab
  have h := mul_mem_wordBall hpa (inv_mem_wordBall hpb)
  have hsum : 8*innerRadius j+8*innerRadius j=16*innerRadius j := by omega
  have hdist : a⁻¹*b∈wordBall m (16*innerRadius j) := by
    simpa [mul_assoc,hsum] using h
  have hbound : 16*innerRadius j≤2*innerRadius (j+1) := by
    rw [innerRadius_succ]
    omega
  exact (innerNet_separated B (j+1)) a ha b hb hab (wordBall_mono hbound hdist)

/-- Prefer a genuine near coarse center; otherwise use the actual cover. -/
def innerParent {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (p : InnerVertex B j) : InnerVertex B (j+1) :=
  if h : ∃a∈innerNet B (j+1),a⁻¹*p.val∈wordBall m (8*innerRadius j) then
    ⟨Classical.choose h,(Classical.choose_spec h).1⟩
  else
    ⟨Classical.choose (innerNet_cover B (j+1) p.val (innerNet_subset B j p.property)),
      (Classical.choose_spec
        (innerNet_cover B (j+1) p.val (innerNet_subset B j p.property))).1⟩

theorem innerParent_of_near {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (p : InnerVertex B j) (a : Point m)
    (ha : a∈innerNet B (j+1))
    (hnear : a⁻¹*p.val∈wordBall m (8*innerRadius j)) :
    (innerParent B j p).val=a := by
  have h : ∃c∈innerNet B (j+1),c⁻¹*p.val∈wordBall m (8*innerRadius j) :=
    ⟨a,ha,hnear⟩
  have hc := Classical.choose_spec h
  have he : Classical.choose h=a :=
    innerNear_unique B j p.val (Classical.choose h) a hc.1 ha hc.2 hnear
  simpa only [innerParent,dif_pos h] using he

theorem innerParent_self {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (p : InnerVertex B j) (hp : p.val∈innerNet B (j+1)) :
    (innerParent B j p).val=p.val := by
  apply innerParent_of_near B j p p.val hp
  simpa only [inv_mul_cancel] using one_mem_wordBall m (8*innerRadius j)

theorem innerParent_surjective {m : ℕ} (B : Finset (Point m)) (j : ℕ) :
    Function.Surjective (innerParent B j) := by
  intro a
  let p : InnerVertex B j :=
    ⟨a.val,innerNet_antitone B (Nat.le_succ j) a.property⟩
  refine ⟨p,Subtype.ext ?_⟩
  exact innerParent_self B j p a.property

theorem innerParent_wordBall {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (p : InnerVertex B j) :
    (innerParent B j p).val⁻¹*p.val∈wordBall m (4*innerRadius (j+1)) := by
  by_cases h : ∃a∈innerNet B (j+1),a⁻¹*p.val∈wordBall m (8*innerRadius j)
  · have hw := (Classical.choose_spec h).2
    have hbound : 8*innerRadius j≤4*innerRadius (j+1) := by
      rw [innerRadius_succ]
      omega
    simpa only [innerParent,dif_pos h] using wordBall_mono hbound hw
  · simpa only [innerParent,dif_neg h] using
      (Classical.choose_spec
        (innerNet_cover B (j+1) p.val (innerNet_subset B j p.property))).2

/-- Labels use this one constructed sequence of parents at every level. -/
def innerLabel {m : ℕ} (B : Finset (Point m)) :
    (j : ℕ)→{x : Point m // x∈B}→InnerVertex B j
  | 0,x => ⟨(baseLabel B x).val,by
      simpa only [innerNet,Nat.mul_zero] using (baseLabel B x).property⟩
  | j+1,x => innerParent B j (innerLabel B j x)

theorem innerLabel_self {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (x : {x : Point m // x∈B}) (hx : x.val∈innerNet B j) :
    (innerLabel B j x).val=x.val := by
  induction j with
  | zero =>
      have h0 : x.val∈nestedNet B 0 := by
        simpa only [innerNet,Nat.mul_zero] using hx
      simpa only [innerLabel,netLabel] using netLabel_self B 0 x h0
  | succ j ih =>
      have hf : x.val∈innerNet B j :=
        innerNet_antitone B (Nat.le_succ j) hx
      have he := ih hf
      have hp : (innerLabel B j x).val∈innerNet B (j+1) := by
        rw [he]
        exact hx
      change (innerParent B j (innerLabel B j x)).val=x.val
      exact (innerParent_self B j (innerLabel B j x) hp).trans he

theorem innerLabel_wordBall {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (x : {x : Point m // x∈B}) :
    (innerLabel B j x).val⁻¹*x.val∈wordBall m (5*innerRadius j) := by
  induction j with
  | zero =>
      exact wordBall_mono (by norm_num [innerRadius]) (baseLabel_wordBall B x)
  | succ j ih =>
      change (innerParent B j (innerLabel B j x)).val⁻¹*x.val∈
        wordBall m (5*innerRadius (j+1))
      have h := mul_mem_wordBall (innerParent_wordBall B j (innerLabel B j x)) ih
      have hraw : (innerParent B j (innerLabel B j x)).val⁻¹*x.val∈
          wordBall m (4*innerRadius (j+1)+5*innerRadius j) := by
        simpa [mul_assoc] using h
      apply wordBall_mono _ hraw
      rw [innerRadius_succ]
      omega

/-- The fine label is close enough that the actual near-parent is forced. -/
theorem innerLabel_succ_of_close {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : Point m) (ha : a∈innerNet B (j+1)) (x : Point m) (hx : x∈B)
    (hax : a⁻¹*x∈wordBall m (2*innerRadius j)) :
    (innerLabel B (j+1) ⟨x,hx⟩).val=a := by
  have h := mul_mem_wordBall hax
    (inv_mem_wordBall (innerLabel_wordBall B j ⟨x,hx⟩))
  have hnear : a⁻¹*(innerLabel B j ⟨x,hx⟩).val∈
      wordBall m (8*innerRadius j) := by
    apply wordBall_mono (by omega : 2*innerRadius j+5*innerRadius j≤8*innerRadius j)
    simpa [mul_assoc] using h
  change (innerParent B j (innerLabel B j ⟨x,hx⟩)).val=a
  exact innerParent_of_near B j (innerLabel B j ⟨x,hx⟩) a ha hnear

/-- Actual cells are finite fibers of the one recursively constructed label. -/
def innerCluster {m : ℕ} (B : Finset (Point m)) (j : ℕ) (a : Point m) :
    Finset (Point m) :=
  B.filter (fun x => ∃hx : x∈B,(innerLabel B j ⟨x,hx⟩).val=a)

theorem mem_innerCluster {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a x : Point m) :
    x∈innerCluster B j a ↔ ∃hx : x∈B,(innerLabel B j ⟨x,hx⟩).val=a := by
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).2
  · rintro ⟨hx,he⟩
    exact Finset.mem_filter.mpr ⟨hx,⟨hx,he⟩⟩

theorem innerCluster_subset {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : Point m) : innerCluster B j a⊆B :=
  Finset.filter_subset _ _

theorem innerCluster_center {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : InnerVertex B j) : a.val∈innerCluster B j a.val := by
  have ha : a.val∈B := innerNet_subset B j a.property
  exact (mem_innerCluster B j a.val a.val).mpr
    ⟨ha,innerLabel_self B j ⟨a.val,ha⟩ a.property⟩

theorem innerCluster_nonempty_iff {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : Point m) : (innerCluster B j a).Nonempty ↔ a∈innerNet B j := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hxB,he⟩ := (mem_innerCluster B j a x).mp hx
    rw [←he]
    exact (innerLabel B j ⟨x,hxB⟩).property
  · intro ha
    exact ⟨a,innerCluster_center B j ⟨a,ha⟩⟩

theorem innerCluster_cover {m : ℕ} (B : Finset (Point m)) (j : ℕ) :
    (innerNet B j).biUnion (innerCluster B j)=B := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨a,_ha,hxa⟩ := Finset.mem_biUnion.mp hx
    exact innerCluster_subset B j a hxa
  · intro x hx
    exact Finset.mem_biUnion.mpr
      ⟨(innerLabel B j ⟨x,hx⟩).val,(innerLabel B j ⟨x,hx⟩).property,
        (mem_innerCluster B j _ x).mpr ⟨hx,rfl⟩⟩

theorem innerCluster_pairwise_disjoint {m : ℕ} (B : Finset (Point m))
    (j : ℕ) :
    (innerNet B j : Set (Point m)).PairwiseDisjoint (innerCluster B j) := by
  intro a _ha b _hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨hx,hla⟩ := (mem_innerCluster B j a x).mp hxa
  obtain ⟨_hx,hlb⟩ := (mem_innerCluster B j b x).mp hxb
  exact hab (hla.symm.trans hlb)

theorem innerCluster_parent_subset {m : ℕ} (B : Finset (Point m))
    (j : ℕ) (a : InnerVertex B j) :
    innerCluster B j a.val⊆innerCluster B (j+1) (innerParent B j a).val := by
  intro x hx
  obtain ⟨hxB,hlabel⟩ := (mem_innerCluster B j a.val x).mp hx
  have he : innerLabel B j ⟨x,hxB⟩=a := Subtype.ext hlabel
  apply (mem_innerCluster B (j+1) (innerParent B j a).val x).mpr
  refine ⟨hxB,?_⟩
  change (innerParent B j (innerLabel B j ⟨x,hxB⟩)).val=(innerParent B j a).val
  rw [he]

/-- Actual nesting holds at arbitrary coarser levels, not only one step. -/
theorem innerCluster_coarsens {m : ℕ} (B : Finset (Point m))
    {j l : ℕ} (hjl : j≤l) (a : InnerVertex B j) :
    ∃b : InnerVertex B l,innerCluster B j a.val⊆innerCluster B l b.val := by
  induction l,hjl using Nat.le_induction with
  | base => exact ⟨a,Finset.Subset.refl _⟩
  | succ l hjl ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨innerParent B l b,
        Finset.Subset.trans hb (innerCluster_parent_subset B l b)⟩

theorem innerCluster_outer {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : Point m) :
    innerCluster B j a⊆leftWordBall a (5*innerRadius j) := by
  intro x hx
  obtain ⟨hxB,he⟩ := (mem_innerCluster B j a x).mp hx
  apply (mem_leftWordBall a x).mpr
  have h := innerLabel_wordBall B j ⟨x,hxB⟩
  rwa [he] at h

/-- The genuine inner ball at every successor level. -/
theorem innerCluster_inner_succ {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : InnerVertex B (j+1)) :
    B∩leftWordBall a.val (innerRadius (j+1)/8)⊆
      innerCluster B (j+1) a.val := by
  intro x hx
  obtain ⟨hxB,hxBall⟩ := Finset.mem_inter.mp hx
  have hword := (mem_leftWordBall a.val x).mp hxBall
  rw [innerRadius_succ_div_eight] at hword
  exact (mem_innerCluster B (j+1) a.val x).mpr
    ⟨hxB,innerLabel_succ_of_close B j a.val a.property x hxB hword⟩

/-- All levels, including the actual zero-radius inner ball at level zero. -/
theorem innerCluster_inner {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : InnerVertex B j) :
    B∩leftWordBall a.val (innerRadius j/8)⊆innerCluster B j a.val := by
  cases j with
  | zero =>
      intro x hx
      obtain ⟨_hxB,hxBall⟩ := Finset.mem_inter.mp hx
      have hword := (mem_leftWordBall a.val x).mp hxBall
      have hzero : innerRadius 0/8=0 := by norm_num [innerRadius]
      rw [hzero] at hword
      obtain ⟨w,hw,he⟩ := hword
      have hwNil : w=[] := by
        cases w with
        | nil => rfl
        | cons z zs =>
            simp only [List.length_cons] at hw
            omega
      have hid : a.val⁻¹*x=1 := by
        simpa only [hwNil,evaluate_nil] using he.symm
      have hxa : x=a.val := by
        simpa [mul_assoc] using congrArg (fun z : Point m => a.val*z) hid
      subst x
      exact innerCluster_center B 0 a
  | succ j => exact innerCluster_inner_succ B j a

theorem innerCluster_geometry {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : InnerVertex B j) :
    B∩leftWordBall a.val (innerRadius j/8)⊆innerCluster B j a.val ∧
      innerCluster B j a.val⊆leftWordBall a.val (5*innerRadius j) :=
  ⟨innerCluster_inner B j a,innerCluster_outer B j a.val⟩

def innerChildren {m : ℕ} (B : Finset (Point m)) (j : ℕ) (a : Point m) :
    Finset (Point m) :=
  (innerNet B j).filter
    (fun x => ∃hx : x∈innerNet B j,(innerParent B j ⟨x,hx⟩).val=a)

theorem mem_innerChildren {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a x : Point m) :
    x∈innerChildren B j a ↔
      ∃hx : x∈innerNet B j,(innerParent B j ⟨x,hx⟩).val=a := by
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).2
  · rintro ⟨hx,he⟩
    exact Finset.mem_filter.mpr ⟨hx,⟨hx,he⟩⟩

theorem innerChildren_located {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a x : Point m) (hx : x∈innerChildren B j a) :
    x∈leftWordBall a (4*innerRadius (j+1)) := by
  obtain ⟨hxN,he⟩ := (mem_innerChildren B j a x).mp hx
  apply (mem_leftWordBall a x).mpr
  have h := innerParent_wordBall B j ⟨x,hxN⟩
  rwa [he] at h

theorem innerChildren_center {m : ℕ} (B : Finset (Point m)) (j : ℕ)
    (a : InnerVertex B (j+1)) : a.val∈innerChildren B j a.val := by
  have hf : a.val∈innerNet B j :=
    innerNet_antitone B (Nat.le_succ j) a.property
  exact (mem_innerChildren B j a.val a.val).mpr
    ⟨hf,innerParent_self B j ⟨a.val,hf⟩ a.property⟩

/-- Exact child decomposition for the actual new near-priority parents. -/
theorem innerCluster_eq_children_union {m : ℕ} (B : Finset (Point m))
    (j : ℕ) (a : Point m) :
    (innerChildren B j a).biUnion (innerCluster B j)=innerCluster B (j+1) a := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hbN,hba⟩ := (mem_innerChildren B j a b).mp hb
    have h := innerCluster_parent_subset B j ⟨b,hbN⟩ hxb
    simpa only [hba] using h
  · intro x hx
    obtain ⟨hxB,hlabel⟩ := (mem_innerCluster B (j+1) a x).mp hx
    let b : InnerVertex B j := innerLabel B j ⟨x,hxB⟩
    have hb : b.val∈innerChildren B j a := by
      apply (mem_innerChildren B j a b.val).mpr
      exact ⟨b.property,hlabel⟩
    exact Finset.mem_biUnion.mpr
      ⟨b.val,hb,(mem_innerCluster B j b.val x).mpr ⟨hxB,rfl⟩⟩

theorem innerCluster_empty (m j : ℕ) (a : Point m) :
    innerCluster (∅ : Finset (Point m)) j a=∅ := by
  simp only [innerCluster,Finset.filter_empty]

theorem innerCluster_singleton {m : ℕ} (x : Point m) (j : ℕ) (a : Point m) :
    innerCluster {x} j a=if a=x then {x} else ∅ := by
  by_cases ha : a=x
  · subst a
    rw [if_pos rfl]
    apply Finset.Subset.antisymm (innerCluster_subset {x} j x)
    intro y hy
    have hyx : y=x := Finset.mem_singleton.mp hy
    subst y
    have hx : x∈innerNet {x} j := by
      rw [innerNet_singleton]
      exact Finset.mem_singleton_self x
    exact innerCluster_center {x} j ⟨x,hx⟩
  · rw [if_neg ha]
    have hn : ¬(innerCluster {x} j a).Nonempty := by
      intro hn
      have hm := (innerCluster_nonempty_iff {x} j a).mp hn
      rw [innerNet_singleton] at hm
      exact ha (Finset.mem_singleton.mp hm)
    exact Finset.not_nonempty_iff_eq_empty.mp hn

/-- Any finite height is a restriction of the same constructed hierarchy. -/
def finiteInnerHierarchy {m : ℕ} (B : Finset (Point m)) (T : ℕ) :
    Fin (T+1)→Finset (Point m) :=
  fun j => innerNet B j.val

theorem finiteInnerHierarchy_spec {m : ℕ} (B : Finset (Point m)) (T : ℕ) :
    (∀j : Fin (T+1),
      finiteInnerHierarchy B T j⊆B ∧
      WordSeparated (innerRadius j.val) (finiteInnerHierarchy B T j) ∧
      (finiteInnerHierarchy B T j).biUnion (innerCluster B j.val)=B ∧
      (finiteInnerHierarchy B T j : Set (Point m)).PairwiseDisjoint (innerCluster B j.val) ∧
      ∀a : InnerVertex B j.val,
        B∩leftWordBall a.val (innerRadius j.val/8)⊆innerCluster B j.val a.val ∧
          innerCluster B j.val a.val⊆leftWordBall a.val (5*innerRadius j.val)) ∧
      ∀j l : Fin (T+1),j.val≤l.val→
        finiteInnerHierarchy B T l⊆finiteInnerHierarchy B T j := by
  refine ⟨?_,?_⟩
  · intro j
    exact ⟨innerNet_subset B j.val,innerNet_separated B j.val,
      innerCluster_cover B j.val,innerCluster_pairwise_disjoint B j.val,
      fun a => innerCluster_geometry B j.val a⟩
  · intro j l hjl
    exact innerNet_antitone B hjl

end
end RicciVerification.L1NestedInnerCells
end

#print axioms RicciVerification.L1NestedInnerCells.innerRadius
#print axioms RicciVerification.L1NestedInnerCells.innerRadius_zero
#print axioms RicciVerification.L1NestedInnerCells.innerRadius_succ
#print axioms RicciVerification.L1NestedInnerCells.innerRadius_eq_dyadic
#print axioms RicciVerification.L1NestedInnerCells.innerRadius_succ_div_eight
#print axioms RicciVerification.L1NestedInnerCells.innerRadius_pos
#print axioms RicciVerification.L1NestedInnerCells.innerNet
#print axioms RicciVerification.L1NestedInnerCells.innerNet_subset
#print axioms RicciVerification.L1NestedInnerCells.innerNet_antitone
#print axioms RicciVerification.L1NestedInnerCells.innerNet_separated
#print axioms RicciVerification.L1NestedInnerCells.innerNet_empty
#print axioms RicciVerification.L1NestedInnerCells.innerNet_singleton
#print axioms RicciVerification.L1NestedInnerCells.InnerVertex
#print axioms RicciVerification.L1NestedInnerCells.innerNet_cover
#print axioms RicciVerification.L1NestedInnerCells.innerNear_unique
#print axioms RicciVerification.L1NestedInnerCells.innerParent
#print axioms RicciVerification.L1NestedInnerCells.innerParent_of_near
#print axioms RicciVerification.L1NestedInnerCells.innerParent_self
#print axioms RicciVerification.L1NestedInnerCells.innerParent_surjective
#print axioms RicciVerification.L1NestedInnerCells.innerParent_wordBall
#print axioms RicciVerification.L1NestedInnerCells.innerLabel
#print axioms RicciVerification.L1NestedInnerCells.innerLabel_self
#print axioms RicciVerification.L1NestedInnerCells.innerLabel_wordBall
#print axioms RicciVerification.L1NestedInnerCells.innerLabel_succ_of_close
#print axioms RicciVerification.L1NestedInnerCells.innerCluster
#print axioms RicciVerification.L1NestedInnerCells.mem_innerCluster
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_subset
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_center
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_nonempty_iff
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_cover
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_pairwise_disjoint
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_parent_subset
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_coarsens
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_outer
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_inner_succ
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_inner
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_geometry
#print axioms RicciVerification.L1NestedInnerCells.innerChildren
#print axioms RicciVerification.L1NestedInnerCells.mem_innerChildren
#print axioms RicciVerification.L1NestedInnerCells.innerChildren_located
#print axioms RicciVerification.L1NestedInnerCells.innerChildren_center
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_eq_children_union
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_empty
#print axioms RicciVerification.L1NestedInnerCells.innerCluster_singleton
#print axioms RicciVerification.L1NestedInnerCells.finiteInnerHierarchy
#print axioms RicciVerification.L1NestedInnerCells.finiteInnerHierarchy_spec
