module

public import RicciVerification.L1SourceIncrementBounds

/-! Genuine splitting of the nonlinear grid increment into actual cell
increments. Disjoint supports and nonnegativity force all inactive-cell
first derivatives to vanish, so the nonlinear cross terms vanish too.
No linearity of the nonlinear increment is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

/-- The actual nonlinear whole-grid increment is the actual cell sum. -/
theorem gridIncrement_eq_sum (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : ℝ} (hA : 0 ≤ A) (w : ℝ × ℝ) :
    intrinsicIncrement ψ (gridBumpSum ψ N M A) w =
      ∑ ij : Fin N × Fin M, intrinsicIncrement ψ (gridBump ψ N M A ij) w := by
  classical
  have hψ : ContDiff ℝ 1 ψ := ψ.smooth.of_le (by simp)
  have hβ : ContDiff ℝ 1 (gridBumpSum ψ N M A) := (gridBumpSum_contDiff ψ N M A).of_le (by simp)
  have hcell (ij : Fin N × Fin M) : ContDiff ℝ 1 (gridBump ψ N M A ij) := (gridBump_contDiff ψ N M A ij).of_le (by simp)
  have hinc (ij : Fin N × Fin M) (hz : gridBump ψ N M A ij w = 0) :
      intrinsicIncrement ψ (gridBump ψ N M A ij) w = 0 := by
    by_contra hn
    exact (intrinsicIncrement_support hψ (hcell ij) (gridBump_nonneg ψ N M hA ij) hn) hz
  by_cases hh : ∃ ij : Fin N × Fin M, gridBump ψ N M A ij w ≠ 0
  · obtain ⟨ij,hij⟩ := hh
    have hz (kl : Fin N × Fin M) (hkl : kl ≠ ij) : gridBump ψ N M A kl w = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (gridBump_pairwise_disjoint ψ hN hM A hkl) hn hij
    have hval : gridBumpSum ψ N M A w = gridBump ψ N M A ij w := by
      unfold gridBumpSum
      apply Finset.sum_eq_single ij
      · intro kl _ hkl
        exact hz kl hkl
      · intro hn
        exact False.elim (hn (Finset.mem_univ ij))
    have hder : fderiv ℝ (gridBumpSum ψ N M A) w = fderiv ℝ (gridBump ψ N M A ij) w := by
      apply ContinuousLinearMap.ext
      intro v
      rw [gridBumpSum_directionalDerivative]
      apply Finset.sum_eq_single ij
      · intro kl _ hkl
        rw [nonnegative_fderiv_zero (gridBump ψ N M A kl)
          (gridBump_nonneg ψ N M hA kl) w (hz kl hkl)]
        rfl
      · intro hn
        exact False.elim (hn (Finset.mem_univ ij))
    have he : intrinsicIncrement ψ (gridBumpSum ψ N M A) w =
        intrinsicIncrement ψ (gridBump ψ N M A ij) w := by
      rw [intrinsicIncrement_divergence (hψ.differentiable (by norm_num) w) (hβ.differentiable (by norm_num) w),
        intrinsicIncrement_divergence (hψ.differentiable (by norm_num) w) ((hcell ij).differentiable (by norm_num) w),
        graphIncrementFlux_verticalDerivative (hψ.differentiable (by norm_num) w) (hβ.differentiable (by norm_num) w),
        graphIncrementFlux_verticalDerivative (hψ.differentiable (by norm_num) w) ((hcell ij).differentiable (by norm_num) w)]
      simp only [graphVerticalDerivative,hder,hval]
    rw [he]
    symm
    apply Finset.sum_eq_single ij
    · intro kl _ hkl
      exact hinc kl (hz kl hkl)
    · intro hn
      exact False.elim (hn (Finset.mem_univ ij))
  · have hz (ij : Fin N × Fin M) : gridBump ψ N M A ij w = 0 := by
      by_contra hn
      exact hh ⟨ij,hn⟩
    have hval : gridBumpSum ψ N M A w = 0 := by simp only [gridBumpSum,hz,Finset.sum_const_zero]
    have hi : intrinsicIncrement ψ (gridBumpSum ψ N M A) w = 0 := by
      by_contra hn
      exact (intrinsicIncrement_support hψ hβ (gridBumpSum_nonneg ψ N M hA) hn) hval
    rw [hi]
    simp only [fun ij => hinc ij (hz ij),Finset.sum_const_zero]

/-- On a nonzero cell increment the genuine whole-grid increment has
exactly the same value. This transfers the actual whole-grid size bound. -/
lemma gridCellIncrement_eq_gridIncrement (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : ℝ} (hA : 0 ≤ A) (ij : Fin N × Fin M) (w : ℝ × ℝ)
    (hi : intrinsicIncrement ψ (gridBump ψ N M A ij) w ≠ 0) :
    intrinsicIncrement ψ (gridBump ψ N M A ij) w = intrinsicIncrement ψ (gridBumpSum ψ N M A) w := by
  classical
  have hψ : ContDiff ℝ 1 ψ := ψ.smooth.of_le (by simp)
  have hb (kl : Fin N × Fin M) : ContDiff ℝ 1 (gridBump ψ N M A kl) := (gridBump_contDiff ψ N M A kl).of_le (by simp)
  have hbi := intrinsicIncrement_support hψ (hb ij) (gridBump_nonneg ψ N M hA ij) hi
  rw [gridIncrement_eq_sum ψ hN hM hA]
  symm
  apply Finset.sum_eq_single ij
  · intro kl _ hkl
    by_contra hn
    have hbk := intrinsicIncrement_support hψ (hb kl) (gridBump_nonneg ψ N M hA kl) hn
    exact Set.disjoint_left.mp (gridBump_pairwise_disjoint ψ hN hM A hkl) hbk hbi
  · intro hn
    exact False.elim (hn (Finset.mem_univ ij))

def sourceCellIncrement (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ)
    (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i))) : ℝ × ℝ → ℝ :=
  intrinsicIncrement (sourceGraph α ρ hα hρ i)
    (gridBump (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
      (1/((α : ℝ)^2*(ρ : ℝ)^i)) ij)

lemma sourceStageIncrement_eq_cell_sum (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) (w : ℝ × ℝ) :
    sourceStageIncrement α ρ hα hρ i w =
      ∑ ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i)), sourceCellIncrement α ρ hα hρ i ij w := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  exact gridIncrement_eq_sum _ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) (by positivity) w

/-- The actual nonlinear cell inherits the full source increment bound,
including at its zero set. -/
theorem sourceCellIncrement_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ)
    (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i))) (w : ℝ × ℝ) :
    |sourceCellIncrement α ρ hα hρ i ij w| ≤ 15*C/(α : ℝ)^2 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  by_cases hi : sourceCellIncrement α ρ hα hρ i ij w = 0
  · rw [hi,abs_zero]
    positivity
  · have he := gridCellIncrement_eq_gridIncrement (sourceGraph α ρ hα hρ i)
      (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i)))
      (show 0 ≤ 1/((α : ℝ)^2*(ρ : ℝ)^i) by positivity) ij w hi
    change |intrinsicIncrement _ _ w| ≤ _
    rw [he]
    exact sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i w

#print axioms gridIncrement_eq_sum
#print axioms gridCellIncrement_eq_gridIncrement
#print axioms sourceStageIncrement_eq_cell_sum
#print axioms sourceCellIncrement_bound

end
end RicciVerification.L1Endpoint
