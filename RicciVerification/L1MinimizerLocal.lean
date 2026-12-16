module

public import RicciVerification.L1CutMinimization
public import RicciVerification.L1GoodRadius
import Mathlib.Tactic.Linarith

/-! Genuine local perimeter control for actual finite-region minimizers.
Removing the cut inside the region gives a real competitor. Its actual
edge energy yields Caccioppoli control by the region's boundary, with no
regularity or perimeter estimate assumed. The H5 ball consequence has
the correct R^5 scaling. This is not an intrinsic corona theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section LocalCut
variable {G : Type*} [Group G] [DecidableEq G]

lemma cut_remove_distance_comparison (A S T : Finset G) (x y : G)
    (hT : x ∈ T → x ∈ S ∧ y ∈ S) :
    (if x ∈ T then |cutIndicator A y-cutIndicator A x| else 0)+
      |cutIndicator (A\S) y-cutIndicator (A\S) x| ≤
        |cutIndicator A y-cutIndicator A x|+|cutIndicator S y-cutIndicator S x| := by
  by_cases hxT : x ∈ T
  · obtain ⟨hxS,hyS⟩ := hT hxT
    simp [hxT,cutIndicator,hxS,hyS]
  · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
      norm_num [hxT,cutIndicator,hxA,hyA,hxS,hyS]

/-- A real finite-region removal competitor controls actual interior
edge increments, before invoking minimality. -/
theorem local_cut_remove_comparison (A S T : Finset G) (g : G)
    (hT : ∀ x ∈ T, x ∈ S ∧ x*g ∈ S) :
    (∑ x ∈ T, |cutIndicator A (x*g)-cutIndicator A x|)+
      (rightBoundaryCard (A\S) g : ℝ) ≤
        (rightBoundaryCard A g : ℝ)+(rightBoundaryCard S g : ℝ) := by
  let f (x : G) : ℝ := if x ∈ T then |cutIndicator A (x*g)-cutIndicator A x| else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := T) (fun x hx => by simp [f,hx])
  have hfSum : (∑' x : G, f x)=∑ x ∈ T, |cutIndicator A (x*g)-cutIndicator A x| := by
    rw [tsum_eq_sum (s := T) (fun x hx => by simp [f,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [f,hx]
  have hc := right_cut_distance_summable (A\S) g
  have ha := right_cut_distance_summable A g
  have hs := right_cut_distance_summable S g
  have hp := Summable.tsum_le_tsum (fun x => cut_remove_distance_comparison A S T x (x*g) (hT x))
    (hf.add hc) (ha.add hs)
  rw [Summable.tsum_add hf hc,Summable.tsum_add ha hs,hfSum] at hp
  simpa only [right_cut_distance_eq_boundary] using hp

lemma remove_is_cut_modification (A S : Finset G) : A ∆ (A\S) ⊆ S := by
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with ha | hb
  · by_contra hs
    exact ha.2 (Finset.mem_sdiff.mpr ⟨ha.1,hs⟩)
  · exact False.elim (hb.2 (Finset.mem_sdiff.mp hb.1).1)

end LocalCut

open RicciVerification.Lattice

/-- Every actual finite-region perimeter minimizer has genuine local
horizontal perimeter bounded by the modification region's boundary. -/
theorem minimizing_local_horizontal_le {m : ℕ} (A S T : Finset (Point m))
    (hmin : ∀ C : Finset (Point m), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hT : ∀ x ∈ T, ∀ s : Letter m, x ∈ S ∧ x*s.value ∈ S) :
    (∑ x ∈ T, ∑ s : Letter m, |cutIndicator A (x*s.value)-cutIndicator A x|) ≤
      (horizontalBoundaryCard S : ℝ) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    local_cut_remove_comparison A S T s.value (fun x hx => hT x hx s))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hb
  have hminNat := hmin (A\S) (remove_is_cut_modification A S)
  have hminReal : (horizontalBoundaryCard A : ℝ) ≤ horizontalBoundaryCard (A\S) := by
    exact_mod_cast hminNat
  have hsum (B : Finset (Point m)) : (∑ s : Letter m, (rightBoundaryCard B s.value : ℝ))=
      (horizontalBoundaryCard B : ℝ) := by simp [horizontalBoundaryCard]
  rw [hsum,hsum,hsum,Finset.sum_comm] at hb
  linarith

/-- The good-radius theorem supplies an actual modification region and
an actual minimizing cut with R^5 local perimeter. All competitors are
finite cuts agreeing with the original cut outside that real region. -/
theorem exists_small_local_perimeter_modification {R : ℕ} (hR : 2 ≤ R)
    (A : Finset (Point 2)) :
    ∃ (r : ℕ) (B : Finset (Point 2)), R ≤ r ∧ r ≤ 2*R ∧
      A ∆ B ⊆ wordBallFinset 2 r ∧
      horizontalBoundaryCard B ≤ horizontalBoundaryCard A ∧
      (∀ C : Finset (Point 2), A ∆ C ⊆ wordBallFinset 2 r →
        horizontalBoundaryCard B ≤ horizontalBoundaryCard C) ∧
      wordHorizontalEnergy (cutIndicator B) (R-1) ≤ 2834352*(R : ℝ)^5 := by
  obtain ⟨r,hr0,hr1,hper⟩ := exists_small_perimeter_word_ball (show 1 ≤ R by omega)
  obtain ⟨B,hmod,hBA,hmin⟩ := exists_perimeter_minimizing_modification A (wordBallFinset 2 r)
  refine ⟨r,B,hr0,hr1,hmod,hBA,hmin,?_⟩
  have hminB : ∀ C : Finset (Point 2), B ∆ C ⊆ wordBallFinset 2 r →
      horizontalBoundaryCard B ≤ horizontalBoundaryCard C := by
    intro C hC
    apply hmin C
    intro x hx
    have hab := Finset.mem_symmDiff.mp hx
    by_cases hxB : x ∈ B
    · rcases hab with ha | hc
      · exact hC (Finset.mem_symmDiff.mpr (Or.inl ⟨hxB,ha.2⟩))
      · exact hmod (Finset.mem_symmDiff.mpr (Or.inr ⟨hxB,hc.2⟩))
    · rcases hab with ha | hc
      · exact hmod (Finset.mem_symmDiff.mpr (Or.inl ⟨ha.1,hxB⟩))
      · exact hC (Finset.mem_symmDiff.mpr (Or.inr ⟨hc.1,hxB⟩))
  have hT (x : Point 2) (hx : x ∈ wordBallFinset 2 (R-1)) (s : Letter 2) :
      x ∈ wordBallFinset 2 r ∧ x*s.value ∈ wordBallFinset 2 r := by
    have hxB := (mem_wordBallFinset x).mp hx
    refine ⟨(mem_wordBallFinset x).mpr (wordBall_mono (by omega) hxB),?_⟩
    apply (mem_wordBallFinset _).mpr
    have hsB : s.value ∈ wordBall 2 1 := ⟨[s],by simp,by simp⟩
    exact wordBall_mono (show (R-1)+1 ≤ r by omega) (mul_mem_wordBall hxB hsB)
  have hb := minimizing_local_horizontal_le B (wordBallFinset 2 r) (wordBallFinset 2 (R-1)) hminB hT
  have he : wordHorizontalEnergy (cutIndicator B) (R-1)=
      ∑ x ∈ wordBallFinset 2 (R-1), ∑ s : Letter 2,
        |cutIndicator B (x*s.value)-cutIndicator B x| := by
    simp only [wordHorizontalEnergy,Real.norm_eq_abs]
  exact he ▸ hb.trans hper

#print axioms local_cut_remove_comparison
#print axioms minimizing_local_horizontal_le
#print axioms exists_small_local_perimeter_modification

end
end RicciVerification.L1Perimeter
