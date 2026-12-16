module

public import RicciVerification.L1MacroscopicChargePacking
public import RicciVerification.HeisenbergZeroDefectClassification
public import RicciVerification.LatticeCoarsePacking
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual nested finite boundary nets in the source word geometry.

This implements a separately credited unexecuted mathematical_review AI
draft, with primary elaboration fixes as recorded. The draft author
participated in upstream actual word packing, run charges, finite tests,
and the NY/CK strategy, and is excluded from independent review of these
bodies. The author ran no Lean, SSH, native checks, logs, or Comparator.

Owned suppliers are L1WordBallPacking.exists_word_separated_net (actual
finite maximal nets), LatticePaths (actual noncommutative word products),
LatticeCoarsePacking (left-anchored packing), and the separately credited
MacroscopicChargePacking/FiniteTestPacking implementations. Canonical
finite sets, choice, finite sums, group cancellation, and natural-number
arithmetic retain the pinned Lean/Mathlib authorship and licenses.

Each level is selected FROM THE PREVIOUS FINER NET. The parent fixes every
center inherited by the next level. Thus the finite cluster partitions
are genuinely nested; they are not independently chosen covers. Every
boundary specialization center remains an actual inside crossing start
of the ORIGINAL global cut, in the original parent word ball.

At level k, separation is the owned WordSeparated (2^k), which excludes
word radius 2*2^k. Parent edges have radius 4*2^k. The exact accumulated
cover radius is 4*2^k-2, and cluster diameter is at most 8*2^k-4.
An ancestor from k to k+d has radius sum_{i<d} 4*2^(k+i), with exact
identity radius+4*2^k=4*2^(k+d). No group factors are commuted.

All finite heights, empty sets, singleton sets, rank zero, and level zero
are retained. A nonempty boundary set in a parent radius-R ball has one
top center whenever R<=2^T, in particular at the finite height T=R.
The immediate branching bound is the actual bulk ballRatioConstant for
ranks one and two. This is NOT a boundary measure/dimension conclusion.

These finite partitions have no claimed inner balls or small boundaries.
No Christ cubes, coarse-cell dilation nesting, stopping-time graph
localization, corona decomposition, bad-profile preservation, or critical
NY vertical bound is asserted. Existing charge bounds below keep their
original horizons; no 14R regularity window is enlarged silently. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false

open scoped BigOperators Pointwise
namespace RicciVerification.L1NestedBoundaryNets
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargePacking
attribute [local instance] Classical.propDecidable

/-- The owned finite maximal-net construction, not an assumed net. -/
def maximalNet {m : ℕ} (B : Finset (Point m)) (r : ℕ) : Finset (Point m) :=
  Classical.choose (exists_word_separated_net B r)

theorem maximalNet_spec {m : ℕ} (B : Finset (Point m)) (r : ℕ) :
    maximalNet B r⊆B ∧ WordSeparated r (maximalNet B r) ∧
      ∀x∈B,∃a∈maximalNet B r,a⁻¹*x∈wordBall m (2*r) :=
  Classical.choose_spec (exists_word_separated_net B r)

/-- The paid cover property implies actual inclusion maximality. -/
theorem maximalNet_maximal {m : ℕ} (B : Finset (Point m)) (r : ℕ)
    (T : Finset (Point m)) (hnet : maximalNet B r⊆T)
    (hT : T⊆B) (hsep : WordSeparated r T) : T=maximalNet B r := by
  apply Finset.Subset.antisymm _ hnet
  intro x hx
  obtain ⟨a,ha,hax⟩ := (maximalNet_spec B r).2.2 x (hT hx)
  by_cases he : a=x
  · simpa only [he] using ha
  · exact False.elim (hsep a (hnet ha) x hx he hax)

/-- Radius zero is also literal: no boundary point is removed. -/
theorem maximalNet_zero {m : ℕ} (B : Finset (Point m)) :
    maximalNet B 0=B := by
  apply Finset.Subset.antisymm (maximalNet_spec B 0).1
  intro x hx
  obtain ⟨a,ha,hab⟩ := (maximalNet_spec B 0).2.2 x hx
  have hab0 : a⁻¹*x∈wordBall m 0 := hab
  obtain ⟨w,hw,he⟩ := hab0
  have hw0 : w.length=0 := by omega
  have hwNil : w=[] := by
    cases w with
    | nil => rfl
    | cons z zs => simp only [List.length_cons] at hw0; omega
  rw [hwNil,evaluate_nil] at he
  have hax : a=x := by
    simpa [mul_assoc] using congrArg (fun z : Point m => a*z) he
  simpa only [hax] using ha

theorem maximalNet_empty (m r : ℕ) :
    maximalNet (∅ : Finset (Point m)) r=∅ := by
  exact Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => Finset.notMem_empty x ((maximalNet_spec ∅ r).1 hx))

theorem maximalNet_singleton {m : ℕ} (x : Point m) (r : ℕ) :
    maximalNet {x} r={x} := by
  apply Finset.Subset.antisymm (maximalNet_spec {x} r).1
  intro y hy
  have hyx : y=x := Finset.mem_singleton.mp hy
  subst y
  obtain ⟨a,ha,_hax⟩ := (maximalNet_spec {x} r).2.2 x (Finset.mem_singleton_self x)
  have hax : a=x := Finset.mem_singleton.mp ((maximalNet_spec {x} r).1 ha)
  simpa only [hax] using ha

theorem maximalNet_nonempty_iff {m : ℕ} (B : Finset (Point m)) (r : ℕ) :
    (maximalNet B r).Nonempty ↔ B.Nonempty := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(maximalNet_spec B r).1 ha⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,_hax⟩ := (maximalNet_spec B r).2.2 x hx
    exact ⟨a,ha⟩

/-- Every coarser level is selected from the previous actual finer level. -/
def nestedNet {m : ℕ} (B : Finset (Point m)) : ℕ→Finset (Point m)
  | 0 => maximalNet B 1
  | k+1 => maximalNet (nestedNet B k) (2^(k+1))

theorem nestedNet_step_subset {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    nestedNet B (k+1)⊆nestedNet B k :=
  (maximalNet_spec (nestedNet B k) (2^(k+1))).1

theorem nestedNet_subset {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    nestedNet B k⊆B := by
  induction k with
  | zero => exact (maximalNet_spec B 1).1
  | succ k ih => exact Finset.Subset.trans (nestedNet_step_subset B k) ih

theorem nestedNet_separated {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    WordSeparated (2^k) (nestedNet B k) := by
  cases k with
  | zero => simpa only [nestedNet,pow_zero] using (maximalNet_spec B 1).2.1
  | succ k => exact (maximalNet_spec (nestedNet B k) (2^(k+1))).2.1

theorem nestedNet_maximal_step {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (T : Finset (Point m)) (hnet : nestedNet B (k+1)⊆T)
    (hT : T⊆nestedNet B k) (hsep : WordSeparated (2^(k+1)) T) :
    T=nestedNet B (k+1) :=
  maximalNet_maximal (nestedNet B k) (2^(k+1)) T hnet hT hsep

theorem nestedNet_parent_exists {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (x : Point m) (hx : x∈nestedNet B k) :
    ∃a∈nestedNet B (k+1),a⁻¹*x∈wordBall m (2*2^(k+1)) :=
  (maximalNet_spec (nestedNet B k) (2^(k+1))).2.2 x hx

theorem nestedNet_antitone {m : ℕ} (B : Finset (Point m))
    {k l : ℕ} (hkl : k≤l) : nestedNet B l⊆nestedNet B k := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hkl
  rw [hd]
  clear hd
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
      exact Finset.Subset.trans (nestedNet_step_subset B (k+d)) ih

theorem nestedNet_empty (m k : ℕ) :
    nestedNet (∅ : Finset (Point m)) k=∅ := by
  induction k with
  | zero => exact maximalNet_empty m 1
  | succ k ih => simpa only [nestedNet,ih] using maximalNet_empty m (2^(k+1))

theorem nestedNet_singleton {m : ℕ} (x : Point m) (k : ℕ) :
    nestedNet {x} k={x} := by
  induction k with
  | zero => exact maximalNet_singleton x 1
  | succ k ih => simpa only [nestedNet,ih] using maximalNet_singleton x (2^(k+1))

theorem nestedNet_nonempty_iff {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    (nestedNet B k).Nonempty ↔ B.Nonempty := by
  induction k with
  | zero => exact maximalNet_nonempty_iff B 1
  | succ k ih =>
      exact (maximalNet_nonempty_iff (nestedNet B k) (2^(k+1))).trans ih

abbrev NetVertex {m : ℕ} (B : Finset (Point m)) (k : ℕ) :=
  {x : Point m // x∈nestedNet B k}

/-- Retraction to the next net, fixing every surviving actual center. -/
def netParent {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (x : NetVertex B k) : NetVertex B (k+1) :=
  if h : x.val∈nestedNet B (k+1) then ⟨x.val,h⟩
  else ⟨Classical.choose (nestedNet_parent_exists B k x.val x.property),
    (Classical.choose_spec (nestedNet_parent_exists B k x.val x.property)).1⟩

theorem netParent_self {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (x : NetVertex B k) (hx : x.val∈nestedNet B (k+1)) :
    (netParent B k x).val=x.val := by
  simp only [netParent,dif_pos hx]

theorem netParent_surjective {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    Function.Surjective (netParent B k) := by
  intro a
  let x : NetVertex B k := ⟨a.val,nestedNet_step_subset B k a.property⟩
  refine ⟨x,Subtype.ext ?_⟩
  exact netParent_self B k x a.property

theorem netParent_wordBall {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (x : NetVertex B k) :
    (netParent B k x).val⁻¹*x.val∈wordBall m (4*2^k) := by
  by_cases hx : x.val∈nestedNet B (k+1)
  · simpa only [netParent,dif_pos hx,inv_mul_cancel] using
      one_mem_wordBall m (4*2^k)
  · have h := (Classical.choose_spec
      (nestedNet_parent_exists B k x.val x.property)).2
    have he : 2*2^(k+1)=4*2^k := by rw [pow_succ];ring
    simpa only [netParent,dif_neg hx,he] using h

def netAncestor {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    (d : ℕ)→NetVertex B k→NetVertex B (k+d)
  | 0,x => x
  | d+1,x => netParent B (k+d) (netAncestor B k d x)

def ancestorRadius (k : ℕ) : ℕ→ℕ
  | 0 => 0
  | d+1 => 4*2^(k+d)+ancestorRadius k d

theorem ancestorRadius_eq_sum (k d : ℕ) :
    ancestorRadius k d=∑i∈Finset.range d,4*2^(k+i) := by
  induction d with
  | zero => simp only [ancestorRadius,Finset.range_zero,Finset.sum_empty]
  | succ d ih =>
      rw [ancestorRadius,Finset.sum_range_succ,ih]
      omega

theorem ancestorRadius_exact (k d : ℕ) :
    ancestorRadius k d+4*2^k=4*2^(k+d) := by
  induction d with
  | zero => simp only [ancestorRadius,Nat.add_zero,Nat.zero_add]
  | succ d ih =>
      change 4*2^(k+d)+ancestorRadius k d+4*2^k=4*2^(k+(d+1))
      rw [Nat.add_succ,pow_succ]
      omega

theorem netAncestor_wordBall {m : ℕ} (B : Finset (Point m)) (k d : ℕ)
    (x : NetVertex B k) :
    (netAncestor B k d x).val⁻¹*x.val∈wordBall m (ancestorRadius k d) := by
  induction d with
  | zero =>
      simpa only [netAncestor,ancestorRadius,inv_mul_cancel] using one_mem_wordBall m 0
  | succ d ih =>
      change (netParent B (k+d) (netAncestor B k d x)).val⁻¹*x.val∈
        wordBall m (4*2^(k+d)+ancestorRadius k d)
      have h := mul_mem_wordBall
        (netParent_wordBall B (k+d) (netAncestor B k d x)) ih
      simpa [mul_assoc] using h

/-- The exact finite geometric sum also gives the convenient uniform radius. -/
theorem netAncestor_wordBall_four {m : ℕ} (B : Finset (Point m)) (k d : ℕ)
    (x : NetVertex B k) :
    (netAncestor B k d x).val⁻¹*x.val∈wordBall m (4*2^(k+d)) := by
  have he := ancestorRadius_exact k d
  exact wordBall_mono (by omega) (netAncestor_wordBall B k d x)

/-- Initial assignment of an actual point, with a self-label on the first net. -/
def baseLabel {m : ℕ} (B : Finset (Point m)) (x : {x : Point m // x∈B}) :
    NetVertex B 0 :=
  if h : x.val∈nestedNet B 0 then ⟨x.val,h⟩
  else ⟨Classical.choose ((maximalNet_spec B 1).2.2 x.val x.property),
    (Classical.choose_spec ((maximalNet_spec B 1).2.2 x.val x.property)).1⟩

theorem baseLabel_wordBall {m : ℕ} (B : Finset (Point m))
    (x : {x : Point m // x∈B}) :
    (baseLabel B x).val⁻¹*x.val∈wordBall m 2 := by
  by_cases hx : x.val∈nestedNet B 0
  · simpa only [baseLabel,dif_pos hx,inv_mul_cancel] using one_mem_wordBall m 2
  · simpa only [baseLabel,dif_neg hx] using
      (Classical.choose_spec ((maximalNet_spec B 1).2.2 x.val x.property)).2

/-- One common assignment through the parent maps, not new labels per scale. -/
def netLabel {m : ℕ} (B : Finset (Point m)) :
    (k : ℕ)→{x : Point m // x∈B}→NetVertex B k
  | 0,x => baseLabel B x
  | k+1,x => netParent B k (netLabel B k x)

def coverRadius : ℕ→ℕ
  | 0 => 2
  | k+1 => 4*2^k+coverRadius k

theorem coverRadius_exact (k : ℕ) : coverRadius k+2=4*2^k := by
  induction k with
  | zero => norm_num [coverRadius]
  | succ k ih =>
      change 4*2^k+coverRadius k+2=4*2^(k+1)
      rw [pow_succ]
      omega

theorem coverRadius_eq_sub (k : ℕ) : coverRadius k=4*2^k-2 := by
  have h := coverRadius_exact k
  omega

theorem netLabel_wordBall {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (x : {x : Point m // x∈B}) :
    (netLabel B k x).val⁻¹*x.val∈wordBall m (coverRadius k) := by
  induction k with
  | zero => exact baseLabel_wordBall B x
  | succ k ih =>
      change (netParent B k (netLabel B k x)).val⁻¹*x.val∈
        wordBall m (4*2^k+coverRadius k)
      have h := mul_mem_wordBall (netParent_wordBall B k (netLabel B k x)) ih
      simpa [mul_assoc] using h

theorem netLabel_self {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (x : {x : Point m // x∈B}) (hx : x.val∈nestedNet B k) :
    (netLabel B k x).val=x.val := by
  induction k with
  | zero => simp only [netLabel,baseLabel,dif_pos hx]
  | succ k ih =>
      have hp : x.val∈nestedNet B k := nestedNet_step_subset B k hx
      have he := ih hp
      have hh : (netLabel B k x).val∈nestedNet B (k+1) := by
        rw [he]
        exact hx
      change (netParent B k (netLabel B k x)).val=x.val
      exact (netParent_self B k (netLabel B k x) hh).trans he

/-- The actual finite assigned boundary pieces. Their geometry is proved below. -/
def netCluster {m : ℕ} (B : Finset (Point m)) (k : ℕ) (a : Point m) :
    Finset (Point m) :=
  B.filter (fun x => ∃hx : x∈B,(netLabel B k ⟨x,hx⟩).val=a)

theorem mem_netCluster {m : ℕ} (B : Finset (Point m)) (k : ℕ) (a x : Point m) :
    x∈netCluster B k a ↔ ∃hx : x∈B,(netLabel B k ⟨x,hx⟩).val=a := by
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).2
  · rintro ⟨hx,he⟩
    exact Finset.mem_filter.mpr ⟨hx,⟨hx,he⟩⟩

theorem netCluster_subset {m : ℕ} (B : Finset (Point m)) (k : ℕ) (a : Point m) :
    netCluster B k a⊆B :=
  Finset.filter_subset _ _

/-- Every net center belongs to its own cluster, so no formal empty vertices. -/
theorem netCluster_center {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (a : NetVertex B k) : a.val∈netCluster B k a.val := by
  have ha : a.val∈B := nestedNet_subset B k a.property
  exact (mem_netCluster B k a.val a.val).mpr
    ⟨ha,netLabel_self B k ⟨a.val,ha⟩ a.property⟩

theorem netCluster_cover {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    (nestedNet B k).biUnion (netCluster B k)=B := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨a,_ha,hxa⟩ := Finset.mem_biUnion.mp hx
    exact netCluster_subset B k a hxa
  · intro x hx
    exact Finset.mem_biUnion.mpr
      ⟨(netLabel B k ⟨x,hx⟩).val,(netLabel B k ⟨x,hx⟩).property,
        (mem_netCluster B k _ x).mpr ⟨hx,rfl⟩⟩

theorem netCluster_pairwise_disjoint {m : ℕ} (B : Finset (Point m)) (k : ℕ) :
    (nestedNet B k : Set (Point m)).PairwiseDisjoint (netCluster B k) := by
  intro a _ha b _hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨hx,hla⟩ := (mem_netCluster B k a x).mp hxa
  obtain ⟨_hx,hlb⟩ := (mem_netCluster B k b x).mp hxb
  exact hab (hla.symm.trans hlb)

/-- Actual cluster inclusion uses the SAME parent map used to define labels. -/
theorem netCluster_parent_subset {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (a : NetVertex B k) :
    netCluster B k a.val⊆netCluster B (k+1) (netParent B k a).val := by
  intro x hx
  obtain ⟨hxB,hlabel⟩ := (mem_netCluster B k a.val x).mp hx
  have he : netLabel B k ⟨x,hxB⟩=a := Subtype.ext hlabel
  apply (mem_netCluster B (k+1) (netParent B k a).val x).mpr
  refine ⟨hxB,?_⟩
  change (netParent B k (netLabel B k ⟨x,hxB⟩)).val=(netParent B k a).val
  rw [he]

theorem netCluster_located {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (a x : Point m) (hx : x∈netCluster B k a) :
    a⁻¹*x∈wordBall m (4*2^k-2) := by
  obtain ⟨hxB,he⟩ := (mem_netCluster B k a x).mp hx
  have h := netLabel_wordBall B k ⟨x,hxB⟩
  rw [he,coverRadius_eq_sub] at h
  exact h

theorem netCluster_diameter {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (a x y : Point m) (hx : x∈netCluster B k a) (hy : y∈netCluster B k a) :
    x⁻¹*y∈wordBall m (8*2^k-4) := by
  have hax := netCluster_located B k a x hx
  have hay := netCluster_located B k a y hy
  have he : (4*2^k-2)+(4*2^k-2)=8*2^k-4 := by
    have hp : 1≤(2 : ℕ)^k := Nat.one_le_two_pow
    omega
  have h := mul_mem_wordBall (inv_mem_wordBall hax) hay
  simpa [mul_assoc,he] using h

/-- Restricting the constructed sequence gives one actual FINITE hierarchy. -/
def finiteHierarchy {m : ℕ} (B : Finset (Point m)) (T : ℕ) :
    Fin (T+1)→Finset (Point m) :=
  fun k => nestedNet B k.val

theorem finiteHierarchy_spec {m : ℕ} (B : Finset (Point m)) (T : ℕ) :
    (∀k : Fin (T+1),finiteHierarchy B T k⊆B ∧
      WordSeparated (2^k.val) (finiteHierarchy B T k) ∧
        (finiteHierarchy B T k).biUnion (netCluster B k.val)=B) ∧
      ∀k l : Fin (T+1),k.val≤l.val→finiteHierarchy B T l⊆finiteHierarchy B T k := by
  refine ⟨?_,?_⟩
  · intro k
    exact ⟨nestedNet_subset B k.val,nestedNet_separated B k.val,netCluster_cover B k.val⟩
  · intro k l hkl
    exact nestedNet_antitone B hkl

/-- Actual immediate children of a center in the next coarser level. -/
def immediateChildren {m : ℕ} (B : Finset (Point m)) (k : ℕ) (a : Point m) :
    Finset (Point m) :=
  (nestedNet B k).filter
    (fun x => ∃hx : x∈nestedNet B k,(netParent B k ⟨x,hx⟩).val=a)

theorem immediateChildren_located {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (a x : Point m) (hx : x∈immediateChildren B k a) :
    x∈leftWordBall a (4*2^k) := by
  obtain ⟨_hx,he⟩ := (Finset.mem_filter.mp hx).2
  apply (mem_leftWordBall a x).mpr
  have h := netParent_wordBall B k ⟨x,_hx⟩
  rwa [he] at h

/-- Exact finite child decomposition; inclusion alone is not used as a
substitute for a coherent hierarchy of assigned pieces. -/
theorem netCluster_eq_children_union {m : ℕ} (B : Finset (Point m)) (k : ℕ)
    (a : Point m) :
    (immediateChildren B k a).biUnion (netCluster B k)=netCluster B (k+1) a := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hbN,hba⟩ := (Finset.mem_filter.mp hb).2
    have h := netCluster_parent_subset B k ⟨b,hbN⟩ hxb
    simpa only [hba] using h
  · intro x hx
    obtain ⟨hxB,hlabel⟩ := (mem_netCluster B (k+1) a x).mp hx
    let b : NetVertex B k := netLabel B k ⟨x,hxB⟩
    have hb : b.val∈immediateChildren B k a := by
      apply Finset.mem_filter.mpr
      refine ⟨b.property,⟨b.property,?_⟩⟩
      exact hlabel
    exact Finset.mem_biUnion.mpr
      ⟨b.val,hb,(mem_netCluster B k b.val x).mpr ⟨hxB,rfl⟩⟩

/-- A bulk branching bound is actually paid from disjoint source-word balls.
It is not a boundary Ahlfors-regularity assertion. -/
theorem immediateChildren_card_le {m : ℕ} (hm : m=1 ∨ m=2)
    (B : Finset (Point m)) (k : ℕ) (a : Point m) :
    (immediateChildren B k a).card≤ballRatioConstant := by
  have hsep : WordSeparated (2^k) (immediateChildren B k a) := by
    intro x hx y hy hxy
    exact nestedNet_separated B k x (Finset.mem_filter.mp hx).1
      y (Finset.mem_filter.mp hy).1 hxy
  have hc := word_separated_packing_card_left a (immediateChildren B k a)
    (fun x hx => immediateChildren_located B k a x hx) hsep
  have hmono : wordBallCard m (4*2^k+2^k)≤wordBallCard m (21*2^k) :=
    wordBallCard_mono_radius (by omega)
  have hbound := hc.trans (hmono.trans (wordBallCard_twentyOne hm Nat.one_le_two_pow))
  have hpos := wordBallCard_pos m (2^k)
  by_contra h
  have hlarge : ballRatioConstant+1≤(immediateChildren B k a).card := by omega
  nlinarith

/-- Finite diameter plus the actual scale separation gives a single root. -/
theorem nestedNet_singleton_of_ball {m R T : ℕ} (B : Finset (Point m))
    (parent : Point m) (hB : ∀x∈B,x∈leftWordBall parent R)
    (hT : R≤2^T) (hne : B.Nonempty) :
    ∃a : Point m,nestedNet B T={a} := by
  obtain ⟨a,ha⟩ := (nestedNet_nonempty_iff B T).mpr hne
  refine ⟨a,Finset.Subset.antisymm ?_ ?_⟩
  · intro b hb
    apply Finset.mem_singleton.mpr
    by_contra hba
    have hpa := (mem_leftWordBall parent a).mp (hB a (nestedNet_subset B T ha))
    have hpb := (mem_leftWordBall parent b).mp (hB b (nestedNet_subset B T hb))
    have hab : a⁻¹*b∈wordBall m (R+R) := by
      simpa [mul_assoc] using mul_mem_wordBall (inv_mem_wordBall hpa) hpb
    have hab' : a⁻¹*b∈wordBall m (2*2^T) := wordBall_mono (by omega) hab
    exact nestedNet_separated B T a ha b hb (Ne.symm hba) hab'
  · intro b hb
    simpa only [Finset.mem_singleton.mp hb] using ha

theorem nat_le_two_pow (n : ℕ) : n≤(2 : ℕ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hp : 1≤(2 : ℕ)^n := Nat.one_le_two_pow
      rw [pow_succ]
      omega

/-- The hierarchy is built from the actual ORIGINAL finite boundary-start set. -/
def boundaryLevel (A : Finset (Point 2)) (parent : Point 2) (R k : ℕ) :
    Finset (Point 2) :=
  nestedNet (actualBoundaryStarts A parent R) k

theorem boundaryLevel_spec (A : Finset (Point 2)) (parent : Point 2) (R k : ℕ) :
    WordSeparated (2^k) (boundaryLevel A parent R k) ∧
      ∀a∈boundaryLevel A parent R k,
        a∈A ∧ a∈leftWordBall parent R ∧ ∃s : Letter 2,a*s.value∉A := by
  refine ⟨nestedNet_separated _ k,?_⟩
  intro a ha
  exact (RicciVerification.L1BoundaryNetMass.mem_actualBoundaryStarts_iff A parent a R).mp
    (nestedNet_subset (actualBoundaryStarts A parent R) k ha)

theorem boundaryLevel_cover (A : Finset (Point 2)) (parent : Point 2) (R k : ℕ) :
    ∀x∈actualBoundaryStarts A parent R,
      ∃a∈boundaryLevel A parent R k,a⁻¹*x∈wordBall 2 (4*2^k-2) := by
  intro x hx
  refine ⟨(netLabel (actualBoundaryStarts A parent R) k ⟨x,hx⟩).val,
    (netLabel (actualBoundaryStarts A parent R) k ⟨x,hx⟩).property,?_⟩
  simpa only [coverRadius_eq_sub] using
    netLabel_wordBall (actualBoundaryStarts A parent R) k ⟨x,hx⟩

/-- A concrete finite height R suffices; no chosen-root premise is hidden. -/
theorem boundaryLevel_finite_root (A : Finset (Point 2)) (parent : Point 2) (R : ℕ)
    (hne : (actualBoundaryStarts A parent R).Nonempty) :
    ∃a : Point 2,boundaryLevel A parent R R={a} := by
  apply nestedNet_singleton_of_ball (actualBoundaryStarts A parent R) parent _ (nat_le_two_pow R) hne
  intro x hx
  exact ((RicciVerification.L1BoundaryNetMass.mem_actualBoundaryStarts_iff A parent x R).mp hx).2.1

/-- All finite levels remain literal boundary points; all assigned pieces
are nested actual subsets with the paid source word-ball geometry. -/
theorem actual_finite_boundary_hierarchy
    (A : Finset (Point 2)) (parent : Point 2) (R T : ℕ) :
    let B := actualBoundaryStarts A parent R
    (∀k : Fin (T+1),finiteHierarchy B T k⊆B ∧
      WordSeparated (2^k.val) (finiteHierarchy B T k) ∧
        (finiteHierarchy B T k).biUnion (netCluster B k.val)=B) ∧
      ∀k l : Fin (T+1),k.val≤l.val→finiteHierarchy B T l⊆finiteHierarchy B T k :=
  finiteHierarchy_spec (actualBoundaryStarts A parent R) T

/-- Existing actual endpoint/run packing applies to THESE coherent nets
with precisely the same outer region and horizon as the generic supplier. -/
theorem boundaryLevel_charge_carleson
    (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    {d H M L R rho : ℕ} (hM : 1≤M) (hword : g∈wordBall 2 d)
    (parent : Point 2) (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho) :
    (∑k∈K,∑a∈boundaryLevel A parent R k,
      ∑j∈RicciVerification.L1MacroscopicChargeBands.dyadicHighBand
        (RicciVerification.L1MacroscopicChargeBands.macroscopicScaleSet M (2^k)) (2^k) L,
        localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j)≤
      ((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d))*
        ((orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho)).card := by
  apply actual_macroscopic_charge_carleson A g hg hM hword parent K
    (fun k => boundaryLevel A parent R k)
  · intro k _hk
    exact (boundaryLevel_spec A parent R k).1
  · intro k _hk a ha
    exact ((boundaryLevel_spec A parent R k).2 a ha).2.1
  · exact hradii

theorem boundaryLevel_regular_bad_mass
    {A : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N) (hM : 1≤M)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (parent : Point 2) (hR : 1≤R) (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (hN : R+(14*(H+4)+M*d)*rho+d≤N) (eta : ℝ) :
    eta*(∑k∈K,((badMacroscopicCenters A g hg H M L eta k
      (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5))≤
        RicciVerification.L1BoundaryNetMass.regularBadMassBudget B d H M L R rho := by
  have h := regular_bad_macroscopic_centers_weighted
    (H:=H) (M:=M) (L:=L) (R:=R) (rho:=rho) hreg hM g hg hword parent K
      (fun k => boundaryLevel A parent R k)
      (fun k _hk => (boundaryLevel_spec A parent R k).1)
      (fun k _hk a ha => ((boundaryLevel_spec A parent R k).2 a ha).2.1)
      hradii (by omega) hN eta
  simpa only [RicciVerification.L1BoundaryNetMass.regularBadMassBudget] using h

/-- Finite-direction union packing needs no disjointness between directions,
and now uses the actual nested centers at every scale. -/
theorem boundaryLevel_family_bad_mass
    {A G : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N)
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0) (hword : ∀g∈G,g∈wordBall 2 d)
    (hM : 1≤M) (parent : Point 2) (hR : 1≤R)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (hN : R+(14*(H+4)+M*d)*rho+d≤N)
    {eta : ℝ} (heta : 0≤eta) :
    eta*(∑k∈K,((RicciVerification.L1SimultaneousGoodScale.familyBadCenters
      A G hproj H M L eta k (boundaryLevel A parent R k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5))≤
      (G.card : ℝ)*RicciVerification.L1BoundaryNetMass.regularBadMassBudget B d H M L R rho := by
  have hcard (k : ℕ) :
      ((RicciVerification.L1SimultaneousGoodScale.familyBadCenters
        A G hproj H M L eta k (boundaryLevel A parent R k)).card : ℝ)≤
      ∑g∈G.attach,((badMacroscopicCenters A g.val (hproj g.val g.property)
        H M L eta k (boundaryLevel A parent R k)).card : ℝ) := by
    have hn : (RicciVerification.L1SimultaneousGoodScale.familyBadCenters
        A G hproj H M L eta k (boundaryLevel A parent R k)).card≤
        ∑g∈G.attach,(badMacroscopicCenters A g.val (hproj g.val g.property)
          H M L eta k (boundaryLevel A parent R k)).card :=
      Finset.card_biUnion_le
    exact_mod_cast hn
  calc
    _≤eta*(∑k∈K,(∑g∈G.attach,((badMacroscopicCenters A g.val
      (hproj g.val g.property) H M L eta k (boundaryLevel A parent R k)).card : ℝ))*
        (((2^k : ℕ) : ℝ)^5)) := by
      apply mul_le_mul_of_nonneg_left _ heta
      exact Finset.sum_le_sum (fun k _hk =>
        mul_le_mul_of_nonneg_right (hcard k) (by positivity))
    _=∑g∈G.attach,eta*(∑k∈K,((badMacroscopicCenters A g.val
      (hproj g.val g.property) H M L eta k (boundaryLevel A parent R k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm,Finset.mul_sum]
    _≤∑_g∈G.attach,RicciVerification.L1BoundaryNetMass.regularBadMassBudget
      B d H M L R rho := by
      apply Finset.sum_le_sum
      intro g _hg
      exact boundaryLevel_regular_bad_mass hreg hM g.val (hproj g.val g.property)
        (hword g.val g.property) parent hR K hradii hN eta
    _=_ := by simp

/-- ALL failed prefix tests on the new coherent hierarchy have the same
finite-direction budget. No lone good center or new regularity window is used. -/
theorem boundaryLevel_failed_prefix_packing
    {A : Finset (Point 2)} {B N n L R rho : ℕ}
    (hreg : SourceRegularThrough A B N) (parent : Point 2) (hR : 1≤R)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (hcapacity : RicciVerification.L1FiniteTestPacking.prefixChargeHorizon n*rho≤N)
    (houter : R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N)
    (hcutoff : RicciVerification.L1FiniteTestPacking.prefixChargeBudget B n/(2 : ℝ)^L+
      4*((n+1 : ℕ) : ℝ)*RicciVerification.L1FiniteTestPacking.prefixTopThreshold n≤
        RicciVerification.L1CountableGoodScale.prefixEta n) :
    RicciVerification.L1FiniteTestPacking.prefixTopThreshold n*
      (∑k∈K,((RicciVerification.L1FiniteTestPacking.failedPrefixCenters
        n A k (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5))≤
      ((RicciVerification.L1CountableGoodScale.prefixDirections n).card : ℝ)*
        RicciVerification.L1BoundaryNetMass.regularBadMassBudget
          B (n+1) (n+1) (n+1) L R rho := by
  have hmass :
      (∑k∈K,((RicciVerification.L1FiniteTestPacking.failedPrefixCenters
        n A k (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5))≤
      ∑k∈K,((RicciVerification.L1SimultaneousGoodScale.familyBadCenters
        A (RicciVerification.L1CountableGoodScale.prefixDirections n)
        (RicciVerification.L1CountableGoodScale.prefixDirections_proj n)
        (n+1) (n+1) L (RicciVerification.L1FiniteTestPacking.prefixTopThreshold n) k
        (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5) := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card
      (RicciVerification.L1FiniteTestPacking.failed_prefix_centers_subset
        hreg (boundaryLevel A parent R k)
        ((Nat.mul_le_mul_left (RicciVerification.L1FiniteTestPacking.prefixChargeHorizon n)
          (hradii k hk)).trans hcapacity) hcutoff)
  exact (mul_le_mul_of_nonneg_left hmass
    (RicciVerification.L1FiniteTestPacking.prefixTopThreshold_pos n).le).trans
      (boundaryLevel_family_bad_mass hreg
        (RicciVerification.L1CountableGoodScale.prefixDirections_proj n)
        (RicciVerification.L1CountableGoodScale.prefixDirections_word n)
        (by omega) parent hR K hradii (by simpa only [Nat.add_assoc] using houter)
        (RicciVerification.L1FiniteTestPacking.prefixTopThreshold_pos n).le)

/-- The finite-test supplier is applied to every eligible failed cluster center.
All constants are chosen before the cut and the finite hierarchy. -/
theorem exists_boundaryLevel_failed_model_packing
    (models : Set (Set (RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace 2)))
    (hclass : RicciVerification.HeisenbergFiniteChargeApproximation.ClassifiesZeroBoxDefects models)
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (K : Finset ℕ),SourceRegularThrough A B N → 1≤R →
      (∀k∈K,n+1≤2^k) → (∀k∈K,2^k≤rho) →
      RicciVerification.L1FiniteTestPacking.prefixChargeHorizon n*rho≤N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N →
      RicciVerification.L1FiniteTestPacking.prefixTopThreshold n*
        (∑k∈K,((RicciVerification.L1FiniteTestPacking.failedModelCenters
          models H epsilon A k (boundaryLevel A parent R k)).card : ℝ)*
            (((2^k : ℕ) : ℝ)^5))≤
        ((RicciVerification.L1CountableGoodScale.prefixDirections n).card : ℝ)*
          RicciVerification.L1BoundaryNetMass.regularBadMassBudget
            B (n+1) (n+1) (n+1) L R rho := by
  obtain ⟨n,hn⟩ :=
    RicciVerification.HeisenbergFiniteChargeApproximation.exists_uniform_finite_recentered_model_test
      models hclass B H epsilon hepsilon
  obtain ⟨L,hL⟩ := RicciVerification.L1FiniteTestPacking.exists_prefix_charge_cutoff B n
  refine ⟨n,L,?_⟩
  intro A N parent R rho K hreg hR hmin hradii hcapacity houter
  have hsub (k : ℕ) (hk : k∈K) :
      RicciVerification.L1FiniteTestPacking.failedModelCenters
        models H epsilon A k (boundaryLevel A parent R k)⊆
      RicciVerification.L1FiniteTestPacking.failedPrefixCenters
        n A k (boundaryLevel A parent R k) := by
    intro a ha
    obtain ⟨haLevel,hfail⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haLevel,?_⟩
    intro htests
    apply hfail
    have hnC : n+1≤RicciVerification.L1FiniteTestPacking.prefixChargeHorizon n := by
      unfold RicciVerification.L1FiniteTestPacking.prefixChargeHorizon
      omega
    have hwindow : (n+1)*2^k≤N :=
      (Nat.mul_le_mul_right (2^k) hnC).trans
        ((Nat.mul_le_mul_left (RicciVerification.L1FiniteTestPacking.prefixChargeHorizon n)
          (hradii k hk)).trans hcapacity)
    exact hn A a (2^k) (hmin k hk) (sourceRegularThrough_mono hreg hwindow) htests
  have hmass :
      (∑k∈K,((RicciVerification.L1FiniteTestPacking.failedModelCenters
        models H epsilon A k (boundaryLevel A parent R k)).card : ℝ)*
          (((2^k : ℕ) : ℝ)^5))≤
      ∑k∈K,((RicciVerification.L1FiniteTestPacking.failedPrefixCenters
        n A k (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5) := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (hsub k hk)
  exact (mul_le_mul_of_nonneg_left hmass
    (RicciVerification.L1FiniteTestPacking.prefixTopThreshold_pos n).le).trans
      (boundaryLevel_failed_prefix_packing hreg parent hR K hradii hcapacity houter hL)

/-- The actual proved H5 classifier discharges the auxiliary model interface.
This remains continuum local approximation on the actual coherent centers,
with the original capacity/outer guards, not a corona or critical endpoint. -/
theorem exists_boundaryLevel_failed_halfspace_packing
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (K : Finset ℕ),SourceRegularThrough A B N → 1≤R →
      (∀k∈K,n+1≤2^k) → (∀k∈K,2^k≤rho) →
      RicciVerification.L1FiniteTestPacking.prefixChargeHorizon n*rho≤N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N →
      RicciVerification.L1FiniteTestPacking.prefixTopThreshold n*
        (∑k∈K,((RicciVerification.L1FiniteTestPacking.failedModelCenters
          RicciVerification.HeisenbergFiniteChargeApproximation.symmetricHalfspaceModels
          H epsilon A k (boundaryLevel A parent R k)).card : ℝ)*
            (((2^k : ℕ) : ℝ)^5))≤
        ((RicciVerification.L1CountableGoodScale.prefixDirections n).card : ℝ)*
          RicciVerification.L1BoundaryNetMass.regularBadMassBudget
            B (n+1) (n+1) (n+1) L R rho :=
  exists_boundaryLevel_failed_model_packing
    RicciVerification.HeisenbergFiniteChargeApproximation.symmetricHalfspaceModels
    RicciVerification.HeisenbergZeroDefectClassification.classifies_symmetricHalfspaceModels
    B H epsilon hepsilon

end
end RicciVerification.L1NestedBoundaryNets
end

#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet
#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet_spec
#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet_maximal
#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet_zero
#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet_empty
#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet_singleton
#print axioms RicciVerification.L1NestedBoundaryNets.maximalNet_nonempty_iff
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_step_subset
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_subset
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_separated
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_maximal_step
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_parent_exists
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_antitone
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_empty
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_singleton
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_nonempty_iff
#print axioms RicciVerification.L1NestedBoundaryNets.NetVertex
#print axioms RicciVerification.L1NestedBoundaryNets.netParent
#print axioms RicciVerification.L1NestedBoundaryNets.netParent_self
#print axioms RicciVerification.L1NestedBoundaryNets.netParent_surjective
#print axioms RicciVerification.L1NestedBoundaryNets.netParent_wordBall
#print axioms RicciVerification.L1NestedBoundaryNets.netAncestor
#print axioms RicciVerification.L1NestedBoundaryNets.ancestorRadius
#print axioms RicciVerification.L1NestedBoundaryNets.ancestorRadius_eq_sum
#print axioms RicciVerification.L1NestedBoundaryNets.ancestorRadius_exact
#print axioms RicciVerification.L1NestedBoundaryNets.netAncestor_wordBall
#print axioms RicciVerification.L1NestedBoundaryNets.netAncestor_wordBall_four
#print axioms RicciVerification.L1NestedBoundaryNets.baseLabel
#print axioms RicciVerification.L1NestedBoundaryNets.baseLabel_wordBall
#print axioms RicciVerification.L1NestedBoundaryNets.netLabel
#print axioms RicciVerification.L1NestedBoundaryNets.coverRadius
#print axioms RicciVerification.L1NestedBoundaryNets.coverRadius_exact
#print axioms RicciVerification.L1NestedBoundaryNets.coverRadius_eq_sub
#print axioms RicciVerification.L1NestedBoundaryNets.netLabel_wordBall
#print axioms RicciVerification.L1NestedBoundaryNets.netLabel_self
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster
#print axioms RicciVerification.L1NestedBoundaryNets.mem_netCluster
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_subset
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_center
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_cover
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_pairwise_disjoint
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_parent_subset
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_located
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_diameter
#print axioms RicciVerification.L1NestedBoundaryNets.finiteHierarchy
#print axioms RicciVerification.L1NestedBoundaryNets.finiteHierarchy_spec
#print axioms RicciVerification.L1NestedBoundaryNets.immediateChildren
#print axioms RicciVerification.L1NestedBoundaryNets.immediateChildren_located
#print axioms RicciVerification.L1NestedBoundaryNets.netCluster_eq_children_union
#print axioms RicciVerification.L1NestedBoundaryNets.immediateChildren_card_le
#print axioms RicciVerification.L1NestedBoundaryNets.nestedNet_singleton_of_ball
#print axioms RicciVerification.L1NestedBoundaryNets.nat_le_two_pow
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_spec
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_cover
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_finite_root
#print axioms RicciVerification.L1NestedBoundaryNets.actual_finite_boundary_hierarchy
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_charge_carleson
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_regular_bad_mass
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_family_bad_mass
#print axioms RicciVerification.L1NestedBoundaryNets.boundaryLevel_failed_prefix_packing
#print axioms RicciVerification.L1NestedBoundaryNets.exists_boundaryLevel_failed_model_packing
#print axioms RicciVerification.L1NestedBoundaryNets.exists_boundaryLevel_failed_halfspace_packing
