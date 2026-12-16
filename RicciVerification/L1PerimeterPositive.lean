module

public import RicciVerification.L1CutMinimization
public import RicciVerification.L1LatticeWordMetric

/-! Genuine positivity/nonvacuity of actual finite-cut perimeter. In every
positive source rank, zero horizontal perimeter forces a finite cut to be
empty. The proof uses proved actual word reachability and the infinite
central integer subgroup. Finite-region minimizing modifications retain
positive perimeter whenever the outside cut is nonempty. These are
regularization/termination ingredients, not the NY vertical theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

lemma rightBoundaryCard_eq_zero_iff {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (g : G) : rightBoundaryCard A g=0 ↔ MulOpposite.op g • A=A := by
  simp [rightBoundaryCard]

open RicciVerification.Lattice

/-- Actual source generators connect the whole infinite lattice, so a
finite cut cannot have vanishing boundary unless it is empty. -/
theorem horizontalBoundaryCard_eq_zero_iff {m : ℕ} (hm : 0<m) (A : Finset (Point m)) :
    horizontalBoundaryCard A=0 ↔ A=∅ := by
  constructor
  · intro hzero
    by_contra hA
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have hAll (b : Point m) : b ∈ A := by
      obtain ⟨R,hg⟩ := wordBall_exhaustive hm (a⁻¹*b)
      have hb := rightBoundaryCard_wordBall_le A hg
      rw [hzero,Nat.mul_zero] at hb
      have ht := (rightBoundaryCard_eq_zero_iff A (a⁻¹*b)).mp (Nat.eq_zero_of_le_zero hb)
      have hmem := Finset.smul_mem_smul_finset (a := MulOpposite.op (a⁻¹*b)) ha
      rw [ht] at hmem
      simpa only [op_smul_eq_mul,mul_inv_cancel_left] using hmem
    letI : Infinite (Point m) := Infinite.of_injective (central m) (by
      intro s t he
      have hz := congrArg Point.z he
      simpa only [central] using hz)
    have heq : (A : Set (Point m))=Set.univ := Set.eq_univ_of_forall hAll
    exact Set.infinite_univ (by rw [←heq];exact A.finite_toSet)
  · intro hA
    subst A
    simp [horizontalBoundaryCard,rightBoundaryCard]

theorem horizontalBoundaryCard_pos {m : ℕ} (hm : 0<m) (A : Finset (Point m))
    (hA : A.Nonempty) : 0<horizontalBoundaryCard A := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact hA.ne_empty ((horizontalBoundaryCard_eq_zero_iff hm A).mp hzero)

/-- A genuine minimizing finite-region modification has zero perimeter
exactly when the region contains every original cut point. -/
theorem minimizing_perimeter_zero_iff {m : ℕ} (hm : 0<m) (A S B : Finset (Point m))
    (hmod : A ∆ B ⊆ S)
    (hmin : ∀ C : Finset (Point m), A ∆ C ⊆ S → horizontalBoundaryCard B ≤ horizontalBoundaryCard C) :
    horizontalBoundaryCard B=0 ↔ A ⊆ S := by
  have hdiff : A ∆ (∅ : Finset (Point m))=A := by simp [Finset.symmDiff_def]
  constructor
  · intro hz
    have hB := (horizontalBoundaryCard_eq_zero_iff hm B).mp hz
    simpa only [hB,hdiff] using hmod
  · intro hAS
    have hb := hmin ∅ (by rw [hdiff];exact hAS)
    have hEmpty : horizontalBoundaryCard (∅ : Finset (Point m))=0 :=
      (horizontalBoundaryCard_eq_zero_iff hm _).mpr rfl
    rw [hEmpty] at hb
    exact Nat.eq_zero_of_le_zero hb

#print axioms horizontalBoundaryCard_eq_zero_iff
#print axioms horizontalBoundaryCard_pos
#print axioms minimizing_perimeter_zero_iff

end
end RicciVerification.L1Perimeter
