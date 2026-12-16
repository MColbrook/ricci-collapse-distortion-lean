module

public import RicciVerification.L1PerimeterPositive
public import RicciVerification.L1WordBallPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Genuine global finite-cut counting on the actual source groups.
A finite cut cannot overlap too many right translates of itself. Actual
injective group multiplication, not an expansion hypothesis, supplies the
count. Averaging this with proved source word telescoping bounds cut
cardinality by radius times its actual horizontal perimeter. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section GroupCount
variable {G : Type*} [Group G] [DecidableEq G]

/-- Actual overlap counts of a finite cut across ANY finite family of
right translations sum to at most the square of its cardinality. -/
theorem right_cut_overlap_sum_le (A T : Finset G) :
    (∑ g ∈ T, (A.filter (fun x => x*g ∈ A)).card) ≤ A.card^2 := by
  have hOne (x : G) : (T.filter (fun g => x*g ∈ A)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun g => x*g)
    · intro g hg
      exact (Finset.mem_filter.mp hg).2
    · intro g hg h hh he
      exact mul_left_cancel he
  calc
    _ = ∑ g ∈ T, ∑ x ∈ A, if x*g ∈ A then (1 : ℕ) else 0 := by simp
    _ = ∑ x ∈ A, ∑ g ∈ T, if x*g ∈ A then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ x ∈ A, (T.filter (fun g => x*g ∈ A)).card := by simp
    _ ≤ ∑ _x ∈ A, A.card := Finset.sum_le_sum fun x _ => hOne x
    _ = _ := by simp [pow_two]

lemma right_cut_card_le_boundary_overlap (A : Finset G) (g : G) :
    A.card ≤ rightBoundaryCard A g+(A.filter (fun x => x*g ∈ A)).card := by
  have hout : (A.filter (fun x => x*g ∉ A)).card ≤ rightBoundaryCard A g := by
    let D := (MulOpposite.op (g⁻¹) • A) ∆ A
    have hmem (x : G) : x ∈ MulOpposite.op (g⁻¹) • A ↔ x*g ∈ A := by
      simp only [Finset.mem_smul_finset,smul_eq_iff_eq_inv_smul,exists_eq_right]
      simp
    have hsub : A.filter (fun x => x*g ∉ A) ⊆ D := by
      intro x hx
      obtain ⟨hxA,hxg⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_symmDiff.mpr (Or.inr ⟨hxA,fun hh => hxg ((hmem x).mp hh)⟩)
    have hb := Finset.card_le_card hsub
    change _ ≤ rightBoundaryCard A (g⁻¹) at hb
    simpa only [rightBoundaryCard_inv] using hb
  have he := Finset.card_filter_add_card_filter_not (s := A) (fun x => x*g ∈ A)
  omega

/-- An exact whole-cut averaging inequality for arbitrary finite group
translation families, including empty cuts and translation families. -/
theorem right_cut_averaging_count (A T : Finset G) :
    A.card*T.card ≤ (∑ g ∈ T, rightBoundaryCard A g)+A.card^2 := by
  have hp := Finset.sum_le_sum (s := T) (fun g _ => right_cut_card_le_boundary_overlap A g)
  rw [Finset.sum_add_distrib] at hp
  have ho := right_cut_overlap_sum_le A T
  simp only [Finset.sum_const,nsmul_eq_mul] at hp
  nlinarith

end GroupCount

open RicciVerification.Lattice

/-- The actual source word boundary bound and actual ball cardinality
force a global finite-cut isoperimetric estimate at every usable scale.
No assumption on where the finite cut lies is made. -/
theorem cut_card_le_radius_perimeter {m R : ℕ} (A : Finset (Point m))
    (hbig : 2*A.card ≤ wordBallCard m R) :
    A.card ≤ 2*R*horizontalBoundaryCard A := by
  let T := wordBallFinset m R
  have hAve := right_cut_averaging_count A T
  have hUpper : (∑ g ∈ T, rightBoundaryCard A g) ≤ T.card*(R*horizontalBoundaryCard A) := by
    calc
      _ ≤ ∑ _g ∈ T, R*horizontalBoundaryCard A := Finset.sum_le_sum fun g hg =>
        rightBoundaryCard_wordBall_le A ((mem_wordBallFinset g).mp hg)
      _ = _ := by simp
  have hN : 0 < T.card := by rw [wordBallFinset_card];exact wordBallCard_pos m R
  have hbig' : 2*A.card ≤ T.card := by simpa only [T,wordBallFinset_card] using hbig
  nlinarith

#print axioms right_cut_overlap_sum_le
#print axioms right_cut_averaging_count
#print axioms cut_card_le_radius_perimeter

end
end RicciVerification.L1Perimeter
