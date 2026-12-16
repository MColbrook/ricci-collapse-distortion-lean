module

public import RicciVerification.L1CutIsoperimetry
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.NormNum

/-! Genuine finite-cut perimeter minimization and submodularity on the
actual source group. Every finite modification region has an actual
perimeter-minimizing cut with the same outside values; no minimizer or
regularity assertion is assumed. The elementary cut uncrossing and
locality facts support the still-open NY regularization/corona process.
They do not themselves assert Ahlfors regularity or the NY inequality. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section CutAlgebra
variable {X : Type*} [DecidableEq X]

lemma cut_union_inter_distance (A B : Finset X) (x y : X) :
    |cutIndicator (A∪B) y-cutIndicator (A∪B) x|+
      |cutIndicator (A∩B) y-cutIndicator (A∩B) x| ≤
        |cutIndicator A y-cutIndicator A x|+|cutIndicator B y-cutIndicator B x| := by
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;>
    norm_num [cutIndicator,hxA,hyA,hxB,hyB]

def cutModificationFamily (A S : Finset X) : Finset (Finset X) :=
  (A∪S).powerset.filter (fun B => A ∆ B ⊆ S)

/-- The powerset only makes the feasible family finite: every actual
finite cut with unchanged outside values is included. -/
theorem mem_cutModificationFamily_iff (A S B : Finset X) :
    B ∈ cutModificationFamily A S ↔ A ∆ B ⊆ S := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,h⟩
    intro x hx
    by_cases hA : x ∈ A
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right _ (h (Finset.mem_symmDiff.mpr (Or.inr ⟨hx,hA⟩)))

/-- A modification really leaves all outside cut values unchanged. -/
theorem cutIndicator_eq_off_modification (A B S : Finset X)
    (hmod : A ∆ B ⊆ S) {x : X} (hx : x ∉ S) : cutIndicator A x=cutIndicator B x := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
  · simp [cutIndicator,hA,hB]
  · exact False.elim (hx (hmod (Finset.mem_symmDiff.mpr (Or.inl ⟨hA,hB⟩))))
  · exact False.elim (hx (hmod (Finset.mem_symmDiff.mpr (Or.inr ⟨hB,hA⟩))))
  · simp [cutIndicator,hA,hB]

end CutAlgebra

section GroupBoundary
variable {G : Type*} [Group G] [DecidableEq G]

/-- Actual translated finite boundary cardinality is submodular. -/
theorem rightBoundaryCard_submodular (A B : Finset G) (g : G) :
    rightBoundaryCard (A∪B) g+rightBoundaryCard (A∩B) g ≤
      rightBoundaryCard A g+rightBoundaryCard B g := by
  have hU := right_cut_distance_summable (A∪B) g
  have hI := right_cut_distance_summable (A∩B) g
  have hA := right_cut_distance_summable A g
  have hB := right_cut_distance_summable B g
  have hp := Summable.tsum_le_tsum (fun x => cut_union_inter_distance A B x (x*g))
    (hU.add hI) (hA.add hB)
  rw [Summable.tsum_add hU hI,Summable.tsum_add hA hB] at hp
  simp only [right_cut_distance_eq_boundary] at hp
  exact_mod_cast hp

/-- Edges wholly outside the actual modification region have exactly
unchanged indicator increments, with the source right orientation. -/
theorem cut_increment_eq_off_modification (A B S : Finset G) (g x : G)
    (hmod : A ∆ B ⊆ S) (hx : x ∉ S) (hxg : x*g ∉ S) :
    cutIndicator A (x*g)-cutIndicator A x=cutIndicator B (x*g)-cutIndicator B x := by
  rw [cutIndicator_eq_off_modification A B S hmod hx,
    cutIndicator_eq_off_modification A B S hmod hxg]

end GroupBoundary

open RicciVerification.Lattice

/-- Genuine source horizontal cut perimeter is submodular, in every rank. -/
theorem horizontalBoundaryCard_submodular {m : ℕ} (A B : Finset (Point m)) :
    horizontalBoundaryCard (A∪B)+horizontalBoundaryCard (A∩B) ≤
      horizontalBoundaryCard A+horizontalBoundaryCard B := by
  unfold horizontalBoundaryCard
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => rightBoundaryCard_submodular A B s.value

/-- A genuine finite-region perimeter minimizer is selected from a finite
feasible powerset. It is minimal among ALL actual finite cuts unchanged
outside S, and its perimeter is at most that of the original cut. -/
theorem exists_perimeter_minimizing_modification {m : ℕ}
    (A S : Finset (Point m)) :
    ∃ B : Finset (Point m), A ∆ B ⊆ S ∧ horizontalBoundaryCard B ≤ horizontalBoundaryCard A ∧
      ∀ C : Finset (Point m), A ∆ C ⊆ S → horizontalBoundaryCard B ≤ horizontalBoundaryCard C := by
  classical
  have hA : A ∈ cutModificationFamily A S := by
    rw [mem_cutModificationFamily_iff]
    simp
  obtain ⟨B,hB,hmin⟩ := (cutModificationFamily A S).exists_min_image
    (fun C : Finset (Point m) => horizontalBoundaryCard C) ⟨A,hA⟩
  refine ⟨B,(mem_cutModificationFamily_iff A S B).mp hB,hmin A hA,?_⟩
  intro C hC
  exact hmin C ((mem_cutModificationFamily_iff A S C).mpr hC)

#print axioms rightBoundaryCard_submodular
#print axioms cut_increment_eq_off_modification
#print axioms horizontalBoundaryCard_submodular
#print axioms exists_perimeter_minimizing_modification

end
end RicciVerification.L1Perimeter
