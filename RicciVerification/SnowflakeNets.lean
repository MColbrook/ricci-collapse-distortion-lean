module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Order.Minimal
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Constructive ingredients for the source's Assouad existence obligation.
Maximal separated nets are obtained by canonical Zorn. Finite coloring is
reused, with attribution, from the Tau Ceti Szekeres-Wilf theorem for arbitrary
vertex types, whose proof uses canonical finite-subgraph compactness.
These general lemmas do not assert doubling or an embedding for the paper's
source metric. All finite cover hypotheses are explicit. -/
@[expose] public section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- Genuine finite ball covers of uniformly bounded cardinality, at half radius.
This is the explicit metric hypothesis needed by the generic construction;
its instantiation for the paper's complete manifold remains separate. -/
def HasHalfBallCovers (N : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → ∃ centers : Finset X, centers.card ≤ N ∧
    ∀ y : X, dist y x < r → ∃ z ∈ centers, dist y z < r/2

/-- Every metric space has a maximal separated net at each positive scale. -/
theorem exists_separated_net {r : ℝ} (hr : 0 < r) :
    ∃ s : Set X, s.Pairwise (fun x y => r ≤ dist x y) ∧
      ∀ x : X, ∃ y ∈ s, dist x y < r := by
  classical
  let P : Set X → Prop := fun s => s.Pairwise (fun x y => r ≤ dist x y)
  obtain ⟨s,hs⟩ := zorn_subset {s : Set X | P s} (by
    intro c hc hchain
    refine ⟨⋃₀ c,?_,fun a ha => Set.subset_sUnion_of_mem ha⟩
    change P (⋃₀ c)
    intro x hx y hy hxy
    obtain ⟨a,ha,hxa⟩ := Set.mem_sUnion.mp hx
    obtain ⟨b,hb,hyb⟩ := Set.mem_sUnion.mp hy
    rcases hchain.total ha hb with hab | hba
    · exact (hc hb) (hab hxa) hyb hxy
    · exact (hc ha) hxa (hba hyb) hxy)
  refine ⟨s,hs.prop,?_⟩
  intro x
  by_contra hx
  push Not at hx
  have hins : P (insert x s) := by
    intro a ha b hb hab
    by_cases hax : a = x
    · subst a
      exact hx b ((Set.mem_insert_iff.mp hb).resolve_left (Ne.symm hab))
    · have has : a ∈ s := (Set.mem_insert_iff.mp ha).resolve_left hax
      by_cases hbx : b = x
      · subst b
        simpa only [dist_comm] using hx a has
      · exact hs.prop has ((Set.mem_insert_iff.mp hb).resolve_left hbx) hab
  have hz : r ≤ 0 := by
    simpa only [dist_self] using hx x (hs.mem_of_prop_insert hins)
  exact (not_le.mpr hr) hz

/-- The actual proximity graph of the net, for finite scale coloring. -/
def nearGraph (s : Set X) (R : ℝ) : SimpleGraph s where
  Adj v w := v ≠ w ∧ dist (v : X) (w : X) < R
  symm := by
    constructor
    intro v w h
    exact ⟨Ne.symm h.1,by simpa only [dist_comm] using h.2⟩
  loopless := by
    constructor
    intro v h
    exact h.1 rfl

/-- A finite local packing bound gives finitely many separated color classes,
even for an infinite net. Reuses
`SimpleGraph.colorable_succ_of_forall_exists_card_le` from canonical Tau Ceti,
Apache-2.0, rather than assuming an infinite coloring theorem. -/
theorem exists_separated_coloring (s : Set X) (R : ℝ) (K : ℕ)
    (hpacking : ∀ (x : X) (t : Finset s),
      (∀ y ∈ t, dist x (y : X) < R) → t.card ≤ K) :
    ∃ color : s → Fin (K+1), ∀ v w : s, v ≠ w → color v = color w →
      R ≤ dist (v : X) (w : X) := by
  classical
  let G := nearGraph s R
  have hcolor : G.Colorable (K+1) := by
    apply SimpleGraph.colorable_succ_of_forall_exists_card_le
    intro t ht
    obtain ⟨v,hv⟩ := ht
    refine ⟨v,hv,?_⟩
    apply hpacking (v : X) (t.filter (fun w => G.Adj v w))
    intro w hw
    exact (Finset.mem_filter.mp hw).2.2
  obtain ⟨c⟩ := hcolor
  refine ⟨c,?_⟩
  intro v w hvw hsame
  by_contra hd
  exact c.valid ⟨hvw,lt_of_not_ge hd⟩ hsame

end
end RicciVerification.Snowflake
