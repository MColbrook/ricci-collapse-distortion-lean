module

public import RicciVerification.L1GridGraph

/-! Actual separation and height bounds of the source finite-grid graph.
The bound is proved from disjoint supports of genuine characteristic
bumps, not by inserting a height property into the construction record. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma gridBump_support_tile (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) :
    Function.support (gridBump ψ N M A ij) ⊆ characteristicTile ψ ψ.lipschitz
      (cellLeft N ij.1) (1/(N : ℝ)) (cellLeft M ij.2) (1/(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  exact characteristicBump_support_tile ψ ψ.lipschitz _ _ _ _ _
    (by positivity) (by positivity) baseBumpFunction_support

/-- Different actual grid bumps have disjoint nonzero supports. -/
theorem gridBump_pairwise_disjoint (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) : Pairwise (fun a b : Fin N × Fin M =>
      Disjoint (Function.support (gridBump ψ N M A a))
        (Function.support (gridBump ψ N M A b))) := by
  intro a b hab
  rcases a with ⟨i,j⟩
  rcases b with ⟨i',j'⟩
  by_cases hi : i = i'
  · subst i'
    have hj : j ≠ j' := by
      intro he
      exact hab (Prod.ext rfl he)
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact (characteristicTile_disjoint_vertical ψ ψ.lipschitz
        (cellLeft N i) _ _ (cellLeft M j) _ (cellLeft M j') _
        (cellRight_le_next hM hj)).mono
        (gridBump_support_tile ψ hN hM A (i,j)) (gridBump_support_tile ψ hN hM A (i,j'))
    · exact ((characteristicTile_disjoint_vertical ψ ψ.lipschitz
        (cellLeft N i) _ _ (cellLeft M j') _ (cellLeft M j) _
        (cellRight_le_next hM hj)).mono
        (gridBump_support_tile ψ hN hM A (i,j')) (gridBump_support_tile ψ hN hM A (i,j))).symm
  · rcases lt_or_gt_of_ne hi with hi | hi
    · exact (characteristicTile_disjoint_horizontal ψ ψ.lipschitz
        (cellLeft N i) _ (cellLeft M j) _ (cellLeft N i') _ (cellLeft M j') _
        (cellRight_le_next hN hi)).mono
        (gridBump_support_tile ψ hN hM A (i,j)) (gridBump_support_tile ψ hN hM A (i',j'))
    · exact ((characteristicTile_disjoint_horizontal ψ ψ.lipschitz
        (cellLeft N i') _ (cellLeft M j') _ (cellLeft N i) _ (cellLeft M j) _
        (cellRight_le_next hN hi)).mono
        (gridBump_support_tile ψ hN hM A (i',j')) (gridBump_support_tile ψ hN hM A (i,j))).symm

/-- The actual entire finite-grid insertion has height at most A,
independently of the number of grid cells. -/
theorem gridBumpSum_height (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : ℝ} (hA : 0 ≤ A) (w : ℝ × ℝ) : |gridBumpSum ψ N M A w| ≤ A := by
  classical
  by_cases hh : ∃ a : Fin N × Fin M, gridBump ψ N M A a w ≠ 0
  · obtain ⟨a,ha⟩ := hh
    have hb (b : Fin N × Fin M) (hba : b ≠ a) : gridBump ψ N M A b w = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (gridBump_pairwise_disjoint ψ hN hM A hba) hn ha
    have he : gridBumpSum ψ N M A w = gridBump ψ N M A a w := by
      apply Finset.sum_eq_single a
      · intro b _ hba
        exact hb b hba
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ a))
    rw [he]
    have hbase (u : ℝ × ℝ) : |baseBumpFunction u| ≤ 1 := by
      rw [abs_of_nonneg (baseBumpFunction_mem u).1]
      exact (baseBumpFunction_mem u).2
    exact (characteristicBump_height ψ ψ.lipschitz _ A _ _ baseBumpFunction hbase w).trans_eq
      (abs_of_nonneg hA)
  · have hz (a : Fin N × Fin M) : gridBump ψ N M A a w = 0 := by
      by_contra hn
      exact hh ⟨a,hn⟩
    simpa only [gridBumpSum,hz,Finset.sum_const_zero,abs_zero] using hA

/-- Exact finite telescoping height bound of the actually constructed
source graph, before any geometric-series simplification. -/
theorem sourceGraph_height_sum (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) (q : ℝ × ℝ) :
    |sourceGraph α ρ hα hρ i q| ≤ ∑ j ∈ Finset.range i, 1/((α : ℝ)^2*(ρ : ℝ)^j) := by
  induction i with
  | zero => simp
  | succ i hi =>
    rw [sourceGraph_succ,Finset.sum_range_succ]
    have hA : 0 ≤ 1/((α : ℝ)^2*(ρ : ℝ)^i) := by
      have ha : (0 : ℝ) < α := by exact_mod_cast hα
      have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
      positivity
    exact (abs_add_le _ _).trans (add_le_add hi (gridBumpSum_height
      (sourceGraph α ρ hα hρ i) (pow_pos hρ i)
      (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) hA q))

#print axioms gridBump_pairwise_disjoint
#print axioms gridBumpSum_height
#print axioms sourceGraph_height_sum

end
end RicciVerification.L1Endpoint
