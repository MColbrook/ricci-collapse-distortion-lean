module

public import RicciVerification.L1MinimizerVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Genuine exterior-volume truncation for actual minimizing cuts. The
complement of a finite group cut is infinite, so it is never substituted
into a finite-cut theorem. Instead T minus A and A union T are actual
finite cuts; their exact boundary comparison proves the exterior annular
recurrence. This preserves all actual source edges and empty cases. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section ExteriorCut
variable {G : Type*} [Group G] [DecidableEq G]

def cutExteriorCross (A T : Finset G) (g : G) : Finset G :=
  (((MulOpposite.op (g⁻¹) • T) ∆ T)\A)

@[simp] lemma mem_cutExteriorCross (A T : Finset G) (g x : G) :
    x ∈ cutExteriorCross A T g ↔ x ∉ A ∧ ¬(x*g ∈ T ↔ x ∈ T) := by
  have hmem : x ∈ MulOpposite.op (g⁻¹) • T ↔ x*g ∈ T := by
    simp only [Finset.mem_smul_finset,smul_eq_iff_eq_inv_smul,exists_eq_right]
    simp
  simp only [cutExteriorCross,Finset.mem_sdiff,Finset.mem_symmDiff,hmem]
  tauto

lemma cut_filling_distance_le (A T : Finset G) (g x : G) :
    |cutIndicator (T\A) (x*g)-cutIndicator (T\A) x|+
      |cutIndicator (A∪T) (x*g)-cutIndicator (A∪T) x| ≤
        |cutIndicator A (x*g)-cutIndicator A x|+
          2*(if x ∈ cutExteriorCross A T g then (1 : ℝ) else 0) := by
  by_cases hxA : x ∈ A <;> by_cases hyA : x*g ∈ A <;>
    by_cases hxT : x ∈ T <;> by_cases hyT : x*g ∈ T <;>
    norm_num [cutIndicator,hxA,hyA,hxT,hyT]

/-- Actual filling comparison uses only genuine finite cuts, including
for exterior density in the infinite ambient lattice. -/
theorem right_boundary_filling_le (A T : Finset G) (g : G) :
    rightBoundaryCard (T\A) g+rightBoundaryCard (A∪T) g ≤
      rightBoundaryCard A g+2*(cutExteriorCross A T g).card := by
  let f (x : G) : ℝ := if x ∈ cutExteriorCross A T g then 1 else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := cutExteriorCross A T g)
    (fun x hx => by simp only [f,ite_eq_right hx])
  have hfSum : (∑' x : G, f x)=((cutExteriorCross A T g).card : ℝ) := by
    rw [tsum_eq_sum (s := cutExteriorCross A T g) (fun x hx => by simp only [f,ite_eq_right hx])]
    calc
      _ = ∑ _x ∈ cutExteriorCross A T g, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by simp only [f,ite_eq_left hx]
      _ = _ := by simp
  have hi := right_cut_distance_summable (T\A) g
  have hr := right_cut_distance_summable (A∪T) g
  have ha := right_cut_distance_summable A g
  have h2 := Summable.mul_left (2 : ℝ) hf
  have hp := Summable.tsum_le_tsum (fun x => cut_filling_distance_le A T g x)
    (hi.add hr) (ha.add h2)
  rw [Summable.tsum_add hi hr,Summable.tsum_add ha h2,
    Summable.tsum_mul_left 2 hf,hfSum] at hp
  simp only [right_cut_distance_eq_boundary] at hp
  exact_mod_cast hp

lemma fill_is_cut_modification (A T : Finset G) : A ∆ (A∪T) ⊆ T := by
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with ha | hb
  · exact False.elim (ha.2 (Finset.mem_union_left _ ha.1))
  · exact (Finset.mem_union.mp hb.1).resolve_left hb.2

end ExteriorCut

open RicciVerification.Lattice

def horizontalExteriorCrossCard {m : ℕ} (A T : Finset (Point m)) : ℕ :=
  ∑ s : Letter m, (cutExteriorCross A T s.value).card

theorem horizontal_boundary_filling_le {m : ℕ} (A T : Finset (Point m)) :
    horizontalBoundaryCard (T\A)+horizontalBoundaryCard (A∪T) ≤
      horizontalBoundaryCard A+2*horizontalExteriorCrossCard A T := by
  unfold horizontalBoundaryCard horizontalExteriorCrossCard
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => right_boundary_filling_le A T s.value

theorem minimizing_cut_exterior_perimeter_le {m : ℕ} (A S T : Finset (Point m))
    (hmin : ∀ C : Finset (Point m), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hTS : T ⊆ S) :
    horizontalBoundaryCard (T\A) ≤ 2*horizontalExteriorCrossCard A T := by
  have hm := hmin (A∪T) ((fill_is_cut_modification A T).trans hTS)
  have hp := horizontal_boundary_filling_le A T
  omega

def localOutsideVolume (A : Finset (Point 2)) (a : Point 2) (R : ℕ) : ℕ :=
  (leftWordBall a R\A).card

lemma localOutsideVolume_monotone (A : Finset (Point 2)) (a : Point 2) {r t : ℕ}
    (hrt : r ≤ t) : localOutsideVolume A a r ≤ localOutsideVolume A a t := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxB,hA⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨(mem_leftWordBall a x).mpr
    (wordBall_mono hrt ((mem_leftWordBall a x).mp hxB)),hA⟩

lemma word_ball_exterior_cross_le_annulus (A : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (s : Letter 2) :
    (cutExteriorCross A (leftWordBall a (r+1)) s.value).card ≤
      ((leftWordBall a (r+2)\leftWordBall a r)\A).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxA,hchange⟩ := (mem_cutExteriorCross A (leftWordBall a (r+1)) s.value x).mp hx
  have hs : s.value ∈ wordBall 2 1 := ⟨[s],by simp,by simp⟩
  have hInner : x ∉ leftWordBall a r := by
    intro hxIn
    have hb := (mem_leftWordBall a x).mp hxIn
    have hxT : x ∈ leftWordBall a (r+1) := (mem_leftWordBall a x).mpr
      (wordBall_mono (by omega) hb)
    have hyT : x*s.value ∈ leftWordBall a (r+1) := (mem_leftWordBall a _).mpr
      (by simpa only [mul_assoc] using mul_mem_wordBall hb hs)
    exact hchange (iff_of_true hyT hxT)
  have hOuter : x ∈ leftWordBall a (r+2) := by
    by_contra hxOut
    have hxT : x ∉ leftWordBall a (r+1) := by
      intro hh
      exact hxOut ((mem_leftWordBall a x).mpr
        (wordBall_mono (by omega) ((mem_leftWordBall a x).mp hh)))
    have hyT : x*s.value ∉ leftWordBall a (r+1) := by
      intro hh
      have hb := mul_mem_wordBall ((mem_leftWordBall a _).mp hh) (inv_mem_wordBall hs)
      apply hxOut
      apply (mem_leftWordBall a x).mpr
      simpa [mul_assoc,Nat.add_assoc] using hb
    exact hchange (iff_of_false hyT hxT)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hOuter,hInner⟩,hxA⟩

lemma cut_exterior_annulus_card (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    ((leftWordBall a (r+2)\leftWordBall a r)\A).card=
      localOutsideVolume A a (r+2)-localOutsideVolume A a r := by
  have hEq : (leftWordBall a (r+2)\leftWordBall a r)\A=
      (leftWordBall a (r+2)\A)\(leftWordBall a r\A) := by
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  rw [hEq,Finset.card_sdiff_of_subset]
  · rfl
  · intro x hx
    obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(mem_leftWordBall a x).mpr
      (wordBall_mono (by omega) ((mem_leftWordBall a x).mp hB)),hA⟩

/-- Genuine exterior-volume recurrence for the actual finite filling
competitor of a minimizing H5 cut. -/
theorem minimizing_cut_ball_exterior_perimeter_le (A S : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a (r+1) ⊆ S) :
    horizontalBoundaryCard (leftWordBall a (r+1)\A) ≤
      16*(localOutsideVolume A a (r+2)-localOutsideVolume A a r) := by
  have hp := minimizing_cut_exterior_perimeter_le A S (leftWordBall a (r+1)) hmin hBall
  have hCross : horizontalExteriorCrossCard A (leftWordBall a (r+1)) ≤
      8*(localOutsideVolume A a (r+2)-localOutsideVolume A a r) := by
    unfold horizontalExteriorCrossCard
    calc
      _ ≤ ∑ _s : Letter 2, ((leftWordBall a (r+2)\leftWordBall a r)\A).card :=
        Finset.sum_le_sum fun s _ => word_ball_exterior_cross_le_annulus A a r s
      _ = _ := by rw [cut_exterior_annulus_card];simp [show Fintype.card (Letter 2)=8 by decide]
  omega

#print axioms right_boundary_filling_le
#print axioms minimizing_cut_exterior_perimeter_le
#print axioms word_ball_exterior_cross_le_annulus
#print axioms minimizing_cut_ball_exterior_perimeter_le

end
end RicciVerification.L1Perimeter
