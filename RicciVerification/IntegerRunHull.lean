module

public import RicciVerification.IntegerRunCharges

/-! Actual coverage between crossings, including complementary gaps.
The construction follows a separately identified unexecuted AI planning
draft by mathematical_review. The primary authors and checks these
bodies. Pinned Mathlib finite extrema and integer intervals retain their
original author and Apache2 attribution. No corona theorem is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 theorem exists_crossing_of_phase_difference (S : Finset ℤ) (a b : ℤ)
    (hab : a≤b) (hphase : ¬(a∈S ↔ b∈S)) :
    ∃q∈crossingStarts S,a≤q ∧ q<b := by
  by_contra h
  apply hphase
  apply phase_constant_of_no_crossing S a b hab
  intro n han hnb hcross
  exact h ⟨n,hcross,han,hnb⟩

 theorem exists_run_cover_between_crossings (S : Finset ℤ) (l x r : ℤ)
    (hl : l∈crossingStarts S) (hr : r∈crossingStarts S) (hlx : l<x) (hxr : x≤r) :
    ∃p∈runTags S,x∈run S p ∧ l≤p ∧ nextCrossing S p≤r := by
  let B := (crossingStarts S).filter (fun p => p<x)
  have hlB : l∈B := Finset.mem_filter.mpr ⟨hl,hlx⟩
  have hB : B.Nonempty := ⟨l,hlB⟩
  let p := B.max' hB
  have hpB : p∈B := Finset.max'_mem _ _
  have hpC : p∈crossingStarts S := (Finset.mem_filter.mp hpB).1
  have hpx : p<x := (Finset.mem_filter.mp hpB).2
  have hlp : l≤p := Finset.le_max' _ _ hlB
  have hpTag : p∈runTags S := Finset.mem_filter.mpr
    ⟨hpC,⟨r,Finset.mem_filter.mpr ⟨hr,by omega⟩⟩⟩
  have hxNext : x≤nextCrossing S p := by
    by_contra h
    have hnB : nextCrossing S p∈B :=
      Finset.mem_filter.mpr ⟨(nextCrossing_spec hpTag).2.1,by omega⟩
    have hnle := Finset.le_max' B (nextCrossing S p) hnB
    have hnpos := (nextCrossing_spec hpTag).1
    omega
  exact ⟨p,hpTag,Finset.mem_Ioc.mpr ⟨hpx,hxNext⟩,hlp,
    (nextCrossing_spec hpTag).2.2 r hr (by omega)⟩

 theorem runs_fill_crossing_hull (S : Finset ℤ) (hC : (crossingStarts S).Nonempty) :
    (runTags S).biUnion (run S)=
      Ioc ((crossingStarts S).min' hC) ((crossingStarts S).max' hC) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,hxp⟩ := Finset.mem_biUnion.mp hx
    have htag := (Finset.mem_filter.mp hp).1
    have hn := (nextCrossing_spec hp).2.1
    have hlow := Finset.min'_le (crossingStarts S) p htag
    have hhigh := Finset.le_max' (crossingStarts S) (nextCrossing S p) hn
    have hxi := Finset.mem_Ioc.mp hxp
    exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro hx
    have hxi := Finset.mem_Ioc.mp hx
    obtain ⟨p,hp,hxp,_,_⟩ := exists_run_cover_between_crossings S _ x _
      (Finset.min'_mem _ _) (Finset.max'_mem _ _) hxi.1 hxi.2
    exact Finset.mem_biUnion.mpr ⟨p,hp,hxp⟩

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.exists_crossing_of_phase_difference
#print axioms RicciVerification.L1Perimeter.IntegerRuns.exists_run_cover_between_crossings
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runs_fill_crossing_hull
