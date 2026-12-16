module

public import RicciVerification.L1MinimizerLocal
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-! Source-oriented left translation of actual finite-cut perimeter and
local energy. The group is noncommutative: left multiplication preserves
right-generator edges by associativity. No right-translation isometry
claim or corona packing is used. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section GroupTranslation
variable {G : Type*} [Group G] [DecidableEq G]

@[simp] theorem cutIndicator_left_smul (A : Finset G) (a x : G) :
    cutIndicator (a • A) (a*x)=cutIndicator A x := by
  simp [cutIndicator]

/-- Actual source right boundaries are invariant under genuine left
translation, for arbitrary finite cuts in any group. -/
theorem rightBoundaryCard_left_smul (A : Finset G) (a g : G) :
    rightBoundaryCard (a • A) g=rightBoundaryCard A g := by
  unfold rightBoundaryCard
  rw [smul_comm (MulOpposite.op g) a A,←Finset.smul_finset_symmDiff]
  exact Finset.card_smul_finset a _

end GroupTranslation

open RicciVerification.Lattice

theorem horizontalBoundaryCard_left_smul {m : ℕ} (A : Finset (Point m)) (a : Point m) :
    horizontalBoundaryCard (a • A)=horizontalBoundaryCard A := by
  simp only [horizontalBoundaryCard,rightBoundaryCard_left_smul]

lemma leftWordBall_eq_smul {m : ℕ} (a : Point m) (R : ℕ) :
    leftWordBall a R=a • wordBallFinset m R := by
  ext x
  rw [mem_leftWordBall]
  simp only [Finset.mem_smul_finset,smul_eq_mul]
  constructor
  · intro hx
    exact ⟨a⁻¹*x,(mem_wordBallFinset _).mpr hx,by simp⟩
  · rintro ⟨y,hy,rfl⟩
    simpa only [inv_mul_cancel_left] using (mem_wordBallFinset y).mp hy

/-- Actual horizontal energy based at any source lattice point. -/
def leftHorizontalEnergy {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (R : ℕ) : ℝ :=
  ∑ x ∈ leftWordBall a R, ∑ s : Letter m, ‖F (x*s.value)-F x‖

theorem leftHorizontalEnergy_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (R : ℕ) :
    leftHorizontalEnergy F a R=wordHorizontalEnergy (fun x => F (a*x)) R := by
  classical
  simp only [leftHorizontalEnergy,leftWordBall,Finset.sum_map,Equiv.toEmbedding_apply]
  change (∑ x ∈ wordBallFinset m R, ∑ s : Letter m, ‖F ((a*x)*s.value)-F (a*x)‖)=_
  simp only [wordHorizontalEnergy,mul_assoc]

/-- A translated good-radius ball still has the same actual horizontal
perimeter; one absolute radius/perimeter bound works at every center. -/
theorem exists_small_perimeter_left_word_ball (a : Point 2) {R : ℕ} (hR : 1 ≤ R) :
    ∃ r : ℕ, R ≤ r ∧ r ≤ 2*R ∧
      (horizontalBoundaryCard (leftWordBall a r) : ℝ) ≤ 2834352*(R : ℝ)^5 := by
  obtain ⟨r,hr0,hr1,hper⟩ := exists_small_perimeter_word_ball hR
  refine ⟨r,hr0,hr1,?_⟩
  simpa only [leftWordBall_eq_smul,horizontalBoundaryCard_left_smul] using hper

/-- Actual finite-region minimization and R^5 local perimeter control at
arbitrary centers. Every constraint is in the actual source word balls. -/
theorem exists_small_local_perimeter_left_modification (a : Point 2) {R : ℕ} (hR : 2 ≤ R)
    (A : Finset (Point 2)) :
    ∃ (r : ℕ) (B : Finset (Point 2)), R ≤ r ∧ r ≤ 2*R ∧
      A ∆ B ⊆ leftWordBall a r ∧
      horizontalBoundaryCard B ≤ horizontalBoundaryCard A ∧
      (∀ C : Finset (Point 2), A ∆ C ⊆ leftWordBall a r →
        horizontalBoundaryCard B ≤ horizontalBoundaryCard C) ∧
      leftHorizontalEnergy (cutIndicator B) a (R-1) ≤ 2834352*(R : ℝ)^5 := by
  obtain ⟨r,hr0,hr1,hper⟩ := exists_small_perimeter_left_word_ball a (show 1 ≤ R by omega)
  obtain ⟨B,hmod,hBA,hmin⟩ := exists_perimeter_minimizing_modification A (leftWordBall a r)
  refine ⟨r,B,hr0,hr1,hmod,hBA,hmin,?_⟩
  have hminB : ∀ C : Finset (Point 2), B ∆ C ⊆ leftWordBall a r →
      horizontalBoundaryCard B ≤ horizontalBoundaryCard C := by
    intro C hC
    apply hmin C
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ha | hc
    · by_cases hxB : x ∈ B
      · exact hC (Finset.mem_symmDiff.mpr (Or.inl ⟨hxB,ha.2⟩))
      · exact hmod (Finset.mem_symmDiff.mpr (Or.inl ⟨ha.1,hxB⟩))
    · by_cases hxB : x ∈ B
      · exact hmod (Finset.mem_symmDiff.mpr (Or.inr ⟨hxB,hc.2⟩))
      · exact hC (Finset.mem_symmDiff.mpr (Or.inr ⟨hc.1,hxB⟩))
  have hT (x : Point 2) (hx : x ∈ leftWordBall a (R-1)) (s : Letter 2) :
      x ∈ leftWordBall a r ∧ x*s.value ∈ leftWordBall a r := by
    have hxB := (mem_leftWordBall a x).mp hx
    refine ⟨(mem_leftWordBall a x).mpr (wordBall_mono (by omega) hxB),?_⟩
    apply (mem_leftWordBall a _).mpr
    have hsB : s.value ∈ wordBall 2 1 := ⟨[s],by simp,by simp⟩
    have hb := wordBall_mono (show (R-1)+1 ≤ r by omega) (mul_mem_wordBall hxB hsB)
    simpa only [mul_assoc] using hb
  have hb := minimizing_local_horizontal_le B (leftWordBall a r) (leftWordBall a (R-1)) hminB hT
  have he : leftHorizontalEnergy (cutIndicator B) a (R-1)=
      ∑ x ∈ leftWordBall a (R-1), ∑ s : Letter 2,
        |cutIndicator B (x*s.value)-cutIndicator B x| := by
    simp only [leftHorizontalEnergy,Real.norm_eq_abs]
  exact he ▸ hb.trans hper

#print axioms rightBoundaryCard_left_smul
#print axioms horizontalBoundaryCard_left_smul
#print axioms leftHorizontalEnergy_eq
#print axioms exists_small_perimeter_left_word_ball
#print axioms exists_small_local_perimeter_left_modification

end
end RicciVerification.L1Perimeter
