module

public import RicciVerification.LatticeCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! Genuine finite maximal nets and uniform packing in the actual source
Heisenberg word balls. No doubling, packing, or corona assertion is an
assumption. The counting supplier is the checked exact source lattice
word-ball estimate. This is bulk geometric infrastructure for the NY
corona route; it does not prove boundary-regularity or corona packing. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def wordBallFinset (m R : ℕ) : Finset (Point m) := (wordBall_finite m R).toFinset

@[simp] lemma mem_wordBallFinset {m R : ℕ} (g : Point m) :
    g ∈ wordBallFinset m R ↔ g ∈ wordBall m R := Set.Finite.mem_toFinset _

@[simp] lemma wordBallFinset_card (m R : ℕ) : (wordBallFinset m R).card = wordBallCard m R :=
  (Nat.card_eq_card_finite_toFinset (wordBall_finite m R)).symm

def leftWordBall {m : ℕ} (g : Point m) (R : ℕ) : Finset (Point m) :=
  (wordBallFinset m R).map (Equiv.mulLeft g).toEmbedding

@[simp] lemma leftWordBall_card {m : ℕ} (g : Point m) (R : ℕ) :
    (leftWordBall g R).card = wordBallCard m R := by simp [leftWordBall]

@[simp] lemma mem_leftWordBall {m R : ℕ} (g h : Point m) :
    h ∈ leftWordBall g R ↔ g⁻¹*h ∈ wordBall m R := by
  simp only [leftWordBall,Finset.mem_map,Equiv.toEmbedding_apply]
  change (∃ k ∈ wordBallFinset m R, g*k=h) ↔ g⁻¹*h ∈ wordBall m R
  constructor
  · rintro ⟨k,hk,rfl⟩
    simpa only [inv_mul_cancel_left] using (mem_wordBallFinset k).mp hk
  · intro hh
    exact ⟨g⁻¹*h,(mem_wordBallFinset _).mpr hh,by simp⟩

/-- Actual disjointness of source translates follows from word separation. -/
theorem leftWordBall_disjoint {m R : ℕ} {g h : Point m}
    (hsep : g⁻¹*h ∉ wordBall m (2*R)) : Disjoint (leftWordBall g R) (leftWordBall h R) := by
  apply Finset.disjoint_left.mpr
  intro q hqg hqh
  have hg := (mem_leftWordBall g q).mp hqg
  have hh := (mem_leftWordBall h q).mp hqh
  have hb := mul_mem_wordBall hg (inv_mem_wordBall hh)
  apply hsep
  simpa [mul_assoc,show R+R=2*R by omega] using hb

def WordSeparated {m : ℕ} (R : ℕ) (S : Finset (Point m)) : Prop :=
  ∀ g ∈ S, ∀ h ∈ S, g ≠ h → g⁻¹*h ∉ wordBall m (2*R)

/-- Exact disjoint-ball volume counting on the actual source group. -/
theorem word_separated_packing_card {m R L : ℕ} (S : Finset (Point m))
    (hS : ∀ g ∈ S, g ∈ wordBall m L) (hsep : WordSeparated R S) :
    S.card*wordBallCard m R ≤ wordBallCard m (L+R) := by
  classical
  have hd : (S : Set (Point m)).PairwiseDisjoint (fun g => leftWordBall g R) := by
    intro g hg h hh hgh
    exact leftWordBall_disjoint (hsep g hg h hh hgh)
  have hsub : S.biUnion (fun g => leftWordBall g R) ⊆ wordBallFinset m (L+R) := by
    intro q hq
    obtain ⟨g,hg,hqg⟩ := Finset.mem_biUnion.mp hq
    apply (mem_wordBallFinset q).mpr
    have hb := mul_mem_wordBall (hS g hg) ((mem_leftWordBall g q).mp hqg)
    simpa only [mul_inv_cancel_left] using hb
  have hc : (S.biUnion (fun g => leftWordBall g R)).card = S.card*wordBallCard m R := by
    rw [Finset.card_biUnion hd]
    simp
  calc
    _ = (S.biUnion (fun g => leftWordBall g R)).card := hc.symm
    _ ≤ (wordBallFinset m (L+R)).card := Finset.card_le_card hsub
    _ = _ := wordBallFinset_card _ _

/-- One absolute packing constant for both source ranks and every R>=1. -/
theorem word_separated_packing_uniform {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 1 ≤ R)
    (S : Finset (Point m)) (hS : ∀ g ∈ S, g ∈ wordBall m (20*R))
    (hsep : WordSeparated R S) : S.card ≤ ballRatioConstant := by
  have hb := word_separated_packing_card S hS hsep
  have hr := wordBallCard_twentyOne hm hR
  have he : 20*R+R=21*R := by omega
  rw [he] at hb
  have hmul := hb.trans hr
  have hc := wordBallCard_pos m R
  by_contra h
  have hh : ballRatioConstant+1 ≤ S.card := by omega
  nlinarith

/-- A finite maximal separated net is actually constructed from the finite
powerset. Every point is covered by a radius-2R translate; no net or
maximality conclusion occurs in the hypotheses. -/
theorem exists_word_separated_net {m : ℕ} (B : Finset (Point m)) (R : ℕ) :
    ∃ S : Finset (Point m), S ⊆ B ∧ WordSeparated R S ∧
      ∀ x ∈ B, ∃ s ∈ S, s⁻¹*x ∈ wordBall m (2*R) := by
  classical
  let P := B.powerset.filter (WordSeparated R)
  have hP : P.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset B),?_⟩⟩
    intro g hg
    exact False.elim (Finset.notMem_empty g hg)
  obtain ⟨S,hS,hmax⟩ := P.exists_max_image Finset.card hP
  have hsubset : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hsep : WordSeparated R S := (Finset.mem_filter.mp hS).2
  refine ⟨S,hsubset,hsep,?_⟩
  intro x hx
  by_contra hcover
  have hno (s : Point m) (hs : s ∈ S) : s⁻¹*x ∉ wordBall m (2*R) :=
    fun hb => hcover ⟨s,hs,hb⟩
  have hxS : x ∉ S := by
    intro hh
    apply hno x hh
    simpa only [inv_mul_cancel] using one_mem_wordBall m (2*R)
  have hsep' : WordSeparated R (insert x S) := by
    intro g hg h hh hgh
    rcases Finset.mem_insert.mp hg with hge | hgS
    · subst g
      rcases Finset.mem_insert.mp hh with hhe | hhS
      · subst h
        exact False.elim (hgh rfl)
      · intro hb
        have hi := inv_mem_wordBall hb
        exact hno h hhS (by simpa only [mul_inv_rev,inv_inv] using hi)
    · rcases Finset.mem_insert.mp hh with hhe | hhS
      · subst h
        exact hno g hgS
      · exact hsep g hgS h hhS hgh
  have hins : insert x S ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsubset),hsep'⟩
  have hc := hmax (insert x S) hins
  rw [Finset.card_insert_of_notMem hxS] at hc
  omega

/-- Genuine uniform word-ball covering, for m=1,2 at every integer scale. -/
theorem exists_uniform_word_ball_net {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 1 ≤ R) :
    ∃ S : Finset (Point m),
      (∀ s ∈ S, s ∈ wordBall m (20*R)) ∧ S.card ≤ ballRatioConstant ∧ WordSeparated R S ∧
        ∀ x ∈ wordBall m (20*R), ∃ s ∈ S, s⁻¹*x ∈ wordBall m (2*R) := by
  obtain ⟨S,hS,hsep,hcover⟩ := exists_word_separated_net (wordBallFinset m (20*R)) R
  have hb (s : Point m) (hs : s ∈ S) := (mem_wordBallFinset s).mp (hS hs)
  exact ⟨S,hb,word_separated_packing_uniform hm hR S hb hsep,hsep,
    fun x hx => hcover x ((mem_wordBallFinset x).mpr hx)⟩

#print axioms word_separated_packing_card
#print axioms word_separated_packing_uniform
#print axioms exists_word_separated_net
#print axioms exists_uniform_word_ball_net

end
end RicciVerification.L1Perimeter
