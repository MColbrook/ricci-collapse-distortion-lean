module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

/-! Actual constant-phase runs of a finite integer cut, including occupied
runs and bounded complementary gaps. The new finite argument follows
separate AI planning informed by Naor--Young2018, sections7-9. Canonical
finite extrema and integer intervals retain Mathlib/Yael Dillies and
original contributor attribution (Apache2). This is not the all-direction
Heisenberg corona theorem. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped symmDiff
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 def crossingStarts (S : Finset ℤ) : Finset ℤ := S∆S.image (fun x => x-1)

 theorem mem_shifted (S : Finset ℤ) (n : ℤ) :
    n∈S.image (fun x => x-1) ↔ n+1∈S := by
  constructor
  · intro h
    obtain ⟨x,hx,hxn⟩ := Finset.mem_image.mp h
    have he : x=n+1 := by omega
    simpa only [he] using hx
  · intro h
    exact Finset.mem_image.mpr ⟨n+1,h,by omega⟩

 theorem mem_crossingStarts (S : Finset ℤ) (n : ℤ) :
    n∈crossingStarts S ↔ ¬(n∈S ↔ n+1∈S) := by
  simp only [crossingStarts,Finset.mem_symmDiff,mem_shifted]
  tauto

 def futureCrossings (S : Finset ℤ) (p : ℤ) : Finset ℤ :=
    (crossingStarts S).filter (fun q => p<q)

 def runTags (S : Finset ℤ) : Finset ℤ :=
    (crossingStarts S).filter (fun p => (futureCrossings S p).Nonempty)

 def nextCrossing (S : Finset ℤ) (p : ℤ) : ℤ :=
    if h : (futureCrossings S p).Nonempty then (futureCrossings S p).min' h else p

 def run (S : Finset ℤ) (p : ℤ) : Finset ℤ := Ioc p (nextCrossing S p)

 theorem nextCrossing_spec {S : Finset ℤ} {p : ℤ} (hp : p∈runTags S) :
    p<nextCrossing S p ∧ nextCrossing S p∈crossingStarts S ∧
      ∀q∈crossingStarts S,p<q → nextCrossing S p≤q := by
  have hf : (futureCrossings S p).Nonempty := (Finset.mem_filter.mp hp).2
  rw [nextCrossing,dif_pos hf]
  have hm := Finset.min'_mem (futureCrossings S p) hf
  have hm' := Finset.mem_filter.mp hm
  refine ⟨hm'.2,hm'.1,?_⟩
  intro q hq hpq
  exact Finset.min'_le _ q (Finset.mem_filter.mpr ⟨hq,hpq⟩)

 theorem no_crossing_between {S : Finset ℤ} {p n : ℤ} (hp : p∈runTags S)
    (hpn : p<n) (hn : n<nextCrossing S p) : n∉crossingStarts S := by
  intro h
  have hm := (nextCrossing_spec hp).2.2 n h hpn
  omega
 theorem phase_constant_of_no_crossing (S : Finset ℤ) (u v : ℤ) (huv : u≤v)
    (hno : ∀n : ℤ,u≤n → n<v → n∉crossingStarts S) : u∈S ↔ v∈S := by
  let N : ℕ := (v-u).toNat
  have hN : u+(N : ℤ)=v := by dsimp [N];omega
  have hall : ∀k : ℕ,k≤N → (u∈S ↔ u+(k : ℤ)∈S) := by
    intro k
    induction k with
    | zero => intro _;simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hnc := hno (u+(k : ℤ)) (by omega) (by omega)
      have hstep : u+(k : ℤ)∈S ↔ u+(k : ℤ)+1∈S := by
        by_contra h
        exact hnc ((mem_crossingStarts S _).mpr h)
      simpa only [Nat.cast_succ,add_assoc] using hprev.trans hstep
  simpa only [hN] using hall N le_rfl

 theorem run_phase {S : Finset ℤ} {p x : ℤ} (hp : p∈runTags S) (hx : x∈run S p) :
    x∈S ↔ p+1∈S := by
  have hxi := Finset.mem_Ioc.mp hx
  apply (phase_constant_of_no_crossing S (p+1) x (by omega) ?_).symm
  intro n hn hnx
  exact no_crossing_between hp (by omega) (by omega)

 theorem run_nonempty {S : Finset ℤ} {p : ℤ} (hp : p∈runTags S) : (run S p).Nonempty := by
  have hn := (nextCrossing_spec hp).1
  exact ⟨p+1,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩⟩

 theorem runs_disjoint_of_lt {S : Finset ℤ} {p q : ℤ}
    (hp : p∈runTags S) (hq : q∈crossingStarts S) (hpq : p<q) : Disjoint (run S p) (run S q) := by
  have hnext := (nextCrossing_spec hp).2.2 q hq hpq
  apply Finset.disjoint_left.mpr
  intro x hxp hxq
  have hxpi := Finset.mem_Ioc.mp hxp
  have hxqi := Finset.mem_Ioc.mp hxq
  omega

 theorem runs_pairwise_disjoint (S : Finset ℤ) :
    (runTags S : Set ℤ).PairwiseDisjoint (run S) := by
  intro p hp q hq hpq
  have hpC := (Finset.mem_filter.mp hp).1
  have hqC := (Finset.mem_filter.mp hq).1
  rcases lt_or_gt_of_ne hpq with hlt|hgt
  · exact runs_disjoint_of_lt hp hqC hlt
  · exact (runs_disjoint_of_lt hq hpC hgt).symm

 theorem exists_run_cover_cut (S : Finset ℤ) (x : ℤ) (hx : x∈S) :
    ∃p∈runTags S,x∈run S p ∧ p+1∈S := by
  have hS : S.Nonempty := ⟨x,hx⟩
  let lo := S.min' hS
  let hi := S.max' hS
  have hloS : lo∈S := Finset.min'_mem _ _
  have hhiS : hi∈S := Finset.max'_mem _ _
  have hlox : lo≤x := Finset.min'_le _ _ hx
  have hxhi : x≤hi := Finset.le_max' _ _ hx
  have hloOut : lo-1∉S := by
    intro h
    have hh : lo≤lo-1 := Finset.min'_le _ _ h
    omega
  have hhiOut : hi+1∉S := by
    intro h
    have hh : hi+1≤hi := Finset.le_max' _ _ h
    omega
  have hloC : lo-1∈crossingStarts S := by
    apply (mem_crossingStarts S _).mpr
    intro h
    have hh := h.mpr (show lo-1+1∈S by simpa using hloS)
    exact hloOut hh
  have hhiC : hi∈crossingStarts S := by
    apply (mem_crossingStarts S _).mpr
    intro h
    exact hhiOut (h.mp hhiS)
  let before := (crossingStarts S).filter (fun p => p<x)
  have hb : before.Nonempty := ⟨lo-1,Finset.mem_filter.mpr ⟨hloC,by omega⟩⟩
  let p := before.max' hb
  have hpB : p∈before := Finset.max'_mem _ _
  have hpC : p∈crossingStarts S := (Finset.mem_filter.mp hpB).1
  have hpx : p<x := (Finset.mem_filter.mp hpB).2
  have hpTag : p∈runTags S := Finset.mem_filter.mpr
    ⟨hpC,⟨hi,Finset.mem_filter.mpr ⟨hhiC,by omega⟩⟩⟩
  have hxNext : x≤nextCrossing S p := by
    by_contra h
    have hnC := (nextCrossing_spec hpTag).2.1
    have hnB : nextCrossing S p∈before := Finset.mem_filter.mpr ⟨hnC,by omega⟩
    have hnle : nextCrossing S p≤p := Finset.le_max' _ _ hnB
    have hnpos := (nextCrossing_spec hpTag).1
    omega
  have hxRun : x∈run S p := Finset.mem_Ioc.mpr ⟨hpx,hxNext⟩
  exact ⟨p,hpTag,hxRun,(run_phase hpTag hxRun).mp hx⟩

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.crossingStarts
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_shifted
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_crossingStarts
#print axioms RicciVerification.L1Perimeter.IntegerRuns.futureCrossings
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runTags
#print axioms RicciVerification.L1Perimeter.IntegerRuns.nextCrossing
#print axioms RicciVerification.L1Perimeter.IntegerRuns.run
#print axioms RicciVerification.L1Perimeter.IntegerRuns.nextCrossing_spec
#print axioms RicciVerification.L1Perimeter.IntegerRuns.no_crossing_between
#print axioms RicciVerification.L1Perimeter.IntegerRuns.phase_constant_of_no_crossing
#print axioms RicciVerification.L1Perimeter.IntegerRuns.run_phase
#print axioms RicciVerification.L1Perimeter.IntegerRuns.run_nonempty
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runs_disjoint_of_lt
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runs_pairwise_disjoint
#print axioms RicciVerification.L1Perimeter.IntegerRuns.exists_run_cover_cut