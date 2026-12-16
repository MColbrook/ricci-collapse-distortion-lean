module

public import RicciVerification.IntegerRunHull

/-! Constructed constant or halfline approximation on each finite integer
window, agreeing at both endpoints. Every disagreement lies in a complete
interior run. This follows explicit separate AI planning, not a cited
unproved lemma. Canonical finite extrema and counting retain Mathlib
Apache2 attribution. The all-direction Heisenberg bridge remains separate. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 def IsMonotoneIntegerSet (P : Set ℤ) : Prop :=
    P=∅ ∨ P=Set.univ ∨ (∃c : ℤ,P=Set.Iic c) ∨ ∃c : ℤ,P=Set.Ioi c

 def completeWindowRunTags (S : Finset ℤ) (u v : ℤ) : Finset ℤ :=
    (runTags S).filter (fun p => u≤p ∧ nextCrossing S p<v)

 def windowDisagreement (S : Finset ℤ) (P : Set ℤ) (u v : ℤ) : Finset ℤ := by
  classical
  exact (Icc u v).filter (fun x => ¬(x∈S ↔ x∈P))

 theorem mem_windowDisagreement (S : Finset ℤ) (P : Set ℤ) (u v x : ℤ) :
    x∈windowDisagreement S P u v ↔ u≤x ∧ x≤v ∧ ¬(x∈S ↔ x∈P) := by
  classical
  simp only [windowDisagreement,Finset.mem_filter,Finset.mem_Icc,and_assoc]

 theorem exists_monotone_integer_approximation (S : Finset ℤ) (u v : ℤ) (huv : u≤v) :
    ∃P : Set ℤ,IsMonotoneIntegerSet P ∧ (u∈P ↔ u∈S) ∧ (v∈P ↔ v∈S) ∧
      windowDisagreement S P u v⊆(completeWindowRunTags S u v).biUnion (run S) := by
  classical
  by_cases hends : u∈S ↔ v∈S
  · let P : Set ℤ := {x | u∈S}
    have hshape : IsMonotoneIntegerSet P := by
      by_cases hu : u∈S
      · right;left;ext x;simp [P,hu]
      · left;ext x;simp [P,hu]
    refine ⟨P,hshape,Iff.rfl,hends,?_⟩
    intro x hx
    obtain ⟨hux,hxv,hdiff⟩ := (mem_windowDisagreement S P u v x).mp hx
    change ¬(x∈S ↔ u∈S) at hdiff
    have hlphase : ¬(u∈S ↔ x∈S) := fun h => hdiff h.symm
    have hrphase : ¬(x∈S ↔ v∈S) := fun h => hdiff (h.trans hends.symm)
    obtain ⟨l,hl,hul,hlx⟩ := exists_crossing_of_phase_difference S u x hux hlphase
    obtain ⟨r,hr,hxr,hrv⟩ := exists_crossing_of_phase_difference S x v hxv hrphase
    obtain ⟨p,hp,hxp,hlp,hnr⟩ := exists_run_cover_between_crossings S l x r hl hr hlx hxr
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨hp,le_trans hul hlp,lt_of_le_of_lt hnr hrv⟩,hxp⟩
  · let W := (crossingStarts S).filter (fun q => u≤q ∧ q<v)
    obtain ⟨w,hw,huw,hwv⟩ := exists_crossing_of_phase_difference S u v huv hends
    have hW : W.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,huw,hwv⟩⟩
    let q := W.max' hW
    have hqW : q∈W := Finset.max'_mem _ _
    obtain ⟨hqC,huq,hqv⟩ := Finset.mem_filter.mp hqW
    have hv : v∈S ↔ u∉S := by tauto
    let P : Set ℤ := if u∈S then Set.Iic q else Set.Ioi q
    have hshape : IsMonotoneIntegerSet P := by
      by_cases hu : u∈S
      · right;right;left;exact ⟨q,by simp only [P,if_pos hu]⟩
      · right;right;right;exact ⟨q,by simp only [P,if_neg hu]⟩
    have hbefore (x : ℤ) (hx : x≤q) : x∈P ↔ u∈S := by
      by_cases hu : u∈S <;> simp [P,hu,hx,not_lt_of_ge hx]
    have hafter (x : ℤ) (hx : q<x) : x∈P ↔ v∈S := by
      rw [hv]
      by_cases hu : u∈S <;> simp [P,hu,hx,not_le_of_gt hx]
    refine ⟨P,hshape,hbefore u huq,hafter v hqv,?_⟩
    intro x hx
    obtain ⟨hux,hxv,hdiff⟩ := (mem_windowDisagreement S P u v x).mp hx
    have hxq : x≤q := by
      by_contra hn
      have hqx : q<x := by omega
      have hphase : x∈S ↔ v∈S := by
        apply phase_constant_of_no_crossing S x v hxv
        intro n hxn hnv hnc
        have hnW : n∈W := Finset.mem_filter.mpr ⟨hnc,by omega,hnv⟩
        have hnq := Finset.le_max' W n hnW
        omega
      exact hdiff (hphase.trans (hafter x hqx).symm)
    have hlphase : ¬(u∈S ↔ x∈S) := by
      intro h
      exact hdiff (h.symm.trans (hbefore x hxq).symm)
    obtain ⟨l,hl,hul,hlx⟩ := exists_crossing_of_phase_difference S u x hux hlphase
    obtain ⟨p,hp,hxp,hlp,hnq⟩ := exists_run_cover_between_crossings S l x q hl hqC hlx hxq
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨hp,le_trans hul hlp,lt_of_le_of_lt hnq hqv⟩,hxp⟩

 theorem exists_monotone_integer_approximation_error (S : Finset ℤ) (u v : ℤ) (huv : u≤v) :
    ∃P : Set ℤ,IsMonotoneIntegerSet P ∧ (u∈P ↔ u∈S) ∧ (v∈P ↔ v∈S) ∧
      (windowDisagreement S P u v).card≤∑p∈completeWindowRunTags S u v,runLength S p := by
  obtain ⟨P,hP,hu,hv,hsub⟩ := exists_monotone_integer_approximation S u v huv
  refine ⟨P,hP,hu,hv,?_⟩
  calc
    _ ≤ ((completeWindowRunTags S u v).biUnion (run S)).card := Finset.card_le_card hsub
    _ ≤ ∑p∈completeWindowRunTags S u v,(run S p).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl (fun p _ => card_run S p)

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.IsMonotoneIntegerSet
#print axioms RicciVerification.L1Perimeter.IntegerRuns.completeWindowRunTags
#print axioms RicciVerification.L1Perimeter.IntegerRuns.windowDisagreement
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_windowDisagreement
#print axioms RicciVerification.L1Perimeter.IntegerRuns.exists_monotone_integer_approximation
#print axioms RicciVerification.L1Perimeter.IntegerRuns.exists_monotone_integer_approximation_error
