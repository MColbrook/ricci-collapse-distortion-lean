module

public import RicciVerification.IntegerCutRuns
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Actual run lengths, dyadic bins and a single endpoint budget across
any finite collection of scales. Every run is charged once at its left
crossing tag; the exact budget constant is one, independent of the cut,
window and scales. Mathlib integer interval cardinality, natural logs and
disjoint finite-union sums are reused with original Apache2 attribution.
This is discrete endpoint counting, not a Heisenberg corona theorem. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 def runLength (S : Finset ℤ) (p : ℤ) : ℕ := (nextCrossing S p-p).toNat

 theorem card_run (S : Finset ℤ) (p : ℤ) : (run S p).card=runLength S p := by
  simp only [run,runLength,Int.card_Ioc]

 theorem runLength_pos {S : Finset ℤ} {p : ℤ} (hp : p∈runTags S) : 0<runLength S p := by
  rw [←card_run]
  exact Finset.card_pos.mpr (run_nonempty hp)

 def runScale (S : Finset ℤ) (p : ℤ) : ℕ := Nat.log2 (runLength S p)

 theorem runScale_bounds {S : Finset ℤ} {p : ℤ} (hp : p∈runTags S) :
    2^runScale S p≤runLength S p ∧ runLength S p<2^(runScale S p+1) := by
  rw [runScale,Nat.log2_eq_log_two]
  exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt (runLength_pos hp)),
    Nat.lt_pow_succ_log_self (by decide : 1<2) _⟩

 def localRunTags (S T : Finset ℤ) (j : ℕ) : Finset ℤ :=
    (runTags S).filter (fun p => runScale S p=j ∧ p∈T)

 def localRunCharge (S T : Finset ℤ) (j : ℕ) : ℕ := (localRunTags S T j).card

 theorem localRunTags_disjoint (S T : Finset ℤ) {i j : ℕ} (hij : i≠j) :
    Disjoint (localRunTags S T i) (localRunTags S T j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have hpi := (Finset.mem_filter.mp hi).2.1
  have hpj := (Finset.mem_filter.mp hj).2.1
  exact hij (hpi.symm.trans hpj)

 theorem local_run_endpoint_budget (S T : Finset ℤ) (J : Finset ℕ) :
    (∑j∈J,localRunCharge S T j)≤((crossingStarts S)∩T).card := by
  have hd : (J : Set ℕ).PairwiseDisjoint (localRunTags S T) := by
    intro i _ j _ hij
    exact localRunTags_disjoint S T hij
  have hsub : J.biUnion (localRunTags S T)⊆(crossingStarts S)∩T := by
    intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    have htag := (Finset.mem_filter.mp hpj).1
    have hT := (Finset.mem_filter.mp hpj).2.2
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp htag).1,hT⟩
  calc
    _ = ∑j∈J,(localRunTags S T j).card := rfl
    _ = (J.biUnion (localRunTags S T)).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := Finset.card_le_card hsub

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.runLength
#print axioms RicciVerification.L1Perimeter.IntegerRuns.card_run
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runLength_pos
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runScale
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runScale_bounds
#print axioms RicciVerification.L1Perimeter.IntegerRuns.localRunTags
#print axioms RicciVerification.L1Perimeter.IntegerRuns.localRunCharge
#print axioms RicciVerification.L1Perimeter.IntegerRuns.localRunTags_disjoint
#print axioms RicciVerification.L1Perimeter.IntegerRuns.local_run_endpoint_budget