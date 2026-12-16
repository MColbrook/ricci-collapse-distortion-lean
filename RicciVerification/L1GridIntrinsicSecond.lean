module

public import RicciVerification.L1BumpIntrinsicSecond
public import RicciVerification.L1GridMixedDerivative

/-! Actual grid second intrinsic derivatives without any cell-count
loss. The proof uses genuine derivative linearity and the actual
disjoint characteristic tiles, then specializes the actual source scale. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma gridBump_intrinsicSecond_support_tile (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (A : ℝ) (ij : Fin N × Fin M) :
    Function.support (graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBump ψ N M A ij))) ⊆
      characteristicTile ψ ψ.lipschitz (cellLeft N ij.1) (1/(N : ℝ))
        (cellLeft M ij.2) (1/(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  exact baseCharacteristicBump_intrinsicSecond_support_tile ψ ψ.lipschitz
    (ψ.smooth.of_le (by simp)) (cellLeft N ij.1,cellLeft M ij.2) A (by positivity) (by positivity)

lemma gridBumpSum_intrinsicSecondDerivative (ψ : CompactGraph) (N M : ℕ) (A : ℝ) (w : ℝ × ℝ) :
    graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBumpSum ψ N M A)) w =
      ∑ ij : Fin N × Fin M, graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBump ψ N M A ij)) w := by
  have he : graphIntrinsicDerivative ψ (gridBumpSum ψ N M A) =
      fun q => ∑ ij : Fin N × Fin M, graphIntrinsicDerivative ψ (gridBump ψ N M A ij) q := by
    funext q
    exact gridBumpSum_directionalDerivative ψ N M A q (intrinsicField ψ q)
  rw [he]
  change (fderiv ℝ (fun q => ∑ ij : Fin N × Fin M,
      graphIntrinsicDerivative ψ (gridBump ψ N M A ij) q) w) (intrinsicField ψ w) = _
  rw [fderiv_fun_sum (fun ij _ =>
    (graphIntrinsicDerivative_contDiff_one ψ _ (ψ.smooth.of_le (by simp))
      ((gridBump_contDiff ψ N M A ij).of_le (by simp))).differentiable (by norm_num) w)]
  simp only [graphIntrinsicDerivative]
  simp

/-- Actual whole-grid intrinsic second partial, with no cardinal factor. -/
theorem gridBumpSum_intrinsicSecond_bound (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (A : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsecond : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C) (w : ℝ × ℝ) :
    |graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBumpSum ψ N M A)) w| ≤
      |A*(N : ℝ)^2| * C := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : Pairwise (fun i j : Fin N × Fin M =>
      Disjoint (Function.support (graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBump ψ N M A i))))
        (Function.support (graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBump ψ N M A j))))) := by
    intro i j hij
    exact (gridTiles_pairwise_disjoint ψ hN hM hij).mono
      (gridBump_intrinsicSecond_support_tile ψ hN hM A i)
      (gridBump_intrinsicSecond_support_tile ψ hN hM A j)
  have hb (ij : Fin N × Fin M) (u : ℝ × ℝ) :
      |graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ (gridBump ψ N M A ij)) u| ≤
        |A*(N : ℝ)^2| * C := by
    have hh := baseCharacteristicBump_intrinsicSecond_bound ψ ψ.lipschitz (ψ.smooth.of_le (by simp))
      (cellLeft N ij.1,cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ)) hsecond u
    have he : A/(1/(N : ℝ))^2 = A*(N : ℝ)^2 := by
      field_simp [hn.ne'] <;> ring
    simpa only [gridBump,he] using hh
  rw [gridBumpSum_intrinsicSecondDerivative]
  exact sum_disjoint_abs_bound _ hd (by positivity) hb w

/-- Actual source-grid intrinsic second partial at its insertion scale. -/
theorem sourceGrid_intrinsicSecond_bound (C : ℝ) (hC : 0 ≤ C)
    (hsecond : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) (q : ℝ × ℝ) :
    |graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
        (gridBumpSum (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
          (1/((α : ℝ)^2*(ρ : ℝ)^i)))) q| ≤ C*(ρ : ℝ)^i/(α : ℝ)^2 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hh := gridBumpSum_intrinsicSecond_bound (sourceGraph α ρ hα hρ i)
    (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i)))
    (1/((α : ℝ)^2*(ρ : ℝ)^i)) hC hsecond q
  have he : (1/((α : ℝ)^2*(ρ : ℝ)^i))*((ρ^i : ℕ) : ℝ)^2 = (ρ : ℝ)^i/(α : ℝ)^2 := by
    push_cast
    field_simp [ha.ne',hr.ne'] <;> ring
  rw [he,abs_of_nonneg (show 0 ≤ (ρ : ℝ)^i/(α : ℝ)^2 by positivity)] at hh
  exact hh.trans_eq (by ring)

#print axioms gridBumpSum_intrinsicSecondDerivative
#print axioms gridBumpSum_intrinsicSecond_bound
#print axioms sourceGrid_intrinsicSecond_bound

end
end RicciVerification.L1Endpoint
