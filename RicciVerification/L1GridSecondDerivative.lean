module

public import RicciVerification.L1BumpSecondBounds
public import RicciVerification.L1GridDerivatives

/-! Actual second vertical derivatives of the genuine finite grid. The
true characteristic tiles are disjoint, and the proved actual second
partials have support in them. Thus the finite grid has the single-cell
scale bound, without a cell-count loss. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma gridTiles_pairwise_disjoint (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Pairwise (fun a b : Fin N × Fin M =>
      Disjoint (characteristicTile ψ ψ.lipschitz (cellLeft N a.1) (1/(N : ℝ))
        (cellLeft M a.2) (1/(M : ℝ)))
      (characteristicTile ψ ψ.lipschitz (cellLeft N b.1) (1/(N : ℝ))
        (cellLeft M b.2) (1/(M : ℝ)))) := by
  intro a b hab
  rcases a with ⟨i,j⟩
  rcases b with ⟨i',j'⟩
  by_cases hi : i = i'
  · subst i'
    have hj : j ≠ j' := by intro he;exact hab (Prod.ext rfl he)
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact characteristicTile_disjoint_vertical ψ ψ.lipschitz _ _ _ _ _ _ _
        (cellRight_le_next hM hj)
    · exact (characteristicTile_disjoint_vertical ψ ψ.lipschitz _ _ _ _ _ _ _
        (cellRight_le_next hM hj)).symm
  · rcases lt_or_gt_of_ne hi with hi | hi
    · exact characteristicTile_disjoint_horizontal ψ ψ.lipschitz _ _ _ _ _ _ _ _
        (cellRight_le_next hN hi)
    · exact (characteristicTile_disjoint_horizontal ψ ψ.lipschitz _ _ _ _ _ _ _ _
        (cellRight_le_next hN hi)).symm

lemma gridBump_second_support_tile (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) :
    Function.support (graphVerticalDerivative (graphVerticalDerivative (gridBump ψ N M A ij))) ⊆
      characteristicTile ψ ψ.lipschitz (cellLeft N ij.1) (1/(N : ℝ))
        (cellLeft M ij.2) (1/(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  exact baseCharacteristicBump_second_support_tile ψ ψ.lipschitz
    (ψ.smooth.of_le (by simp)) (cellLeft N ij.1,cellLeft M ij.2) A (by positivity) (by positivity)

lemma gridBumpSum_verticalSecondDerivative (ψ : CompactGraph) (N M : ℕ) (A : ℝ) (w : ℝ × ℝ) :
    graphVerticalDerivative (graphVerticalDerivative (gridBumpSum ψ N M A)) w =
      ∑ ij : Fin N × Fin M, graphVerticalDerivative (graphVerticalDerivative (gridBump ψ N M A ij)) w := by
  have he : graphVerticalDerivative (gridBumpSum ψ N M A) =
      fun q => ∑ ij : Fin N × Fin M, graphVerticalDerivative (gridBump ψ N M A ij) q := by
    funext q
    exact gridBumpSum_directionalDerivative ψ N M A q ((0 : ℝ),1)
  rw [he]
  change (fderiv ℝ (fun q => ∑ ij : Fin N × Fin M,
      graphVerticalDerivative (gridBump ψ N M A ij) q) w) ((0 : ℝ),1) = _
  rw [fderiv_fun_sum (fun ij _ =>
    (graphVerticalDerivative_contDiff_one _ ((gridBump_contDiff ψ N M A ij).of_le (by simp))).differentiable
      (by norm_num) w)]
  simp only [graphVerticalDerivative]
  simp

/-- Genuine whole-grid second partial bound, using any valid sharper
Lipschitz witness for the same actual source graph. -/
theorem gridBumpSum_second_bound (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (A : ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)/(N : ℝ) ≤ Real.log 2)
    (hsecond : ∀ u, |graphVerticalDerivative (graphVerticalDerivative ψ) u| ≤ B)
    (hDz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hDzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (w : ℝ × ℝ) :
    |graphVerticalDerivative (graphVerticalDerivative (gridBumpSum ψ N M A)) w| ≤
      4*|A*(M : ℝ)| * C*(B/(N : ℝ)+(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : Pairwise (fun i j : Fin N × Fin M =>
      Disjoint (Function.support (graphVerticalDerivative (graphVerticalDerivative (gridBump ψ N M A i))))
        (Function.support (graphVerticalDerivative (graphVerticalDerivative (gridBump ψ N M A j))))) := by
    intro i j hij
    exact (gridTiles_pairwise_disjoint ψ hN hM hij).mono
      (gridBump_second_support_tile ψ hN hM A i) (gridBump_second_support_tile ψ hN hM A j)
  have hb (ij : Fin N × Fin M) (u : ℝ × ℝ) :
      |graphVerticalDerivative (graphVerticalDerivative (gridBump ψ N M A ij)) u| ≤
        4*|A*(M : ℝ)| * C*(B/(N : ℝ)+(M : ℝ)) := by
    have he := characteristicBump_witness_independent ψ ψ.lipschitz hψ
      (cellLeft N ij.1,cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ)) baseBumpFunction
    unfold gridBump
    rw [he]
    have hh := baseCharacteristicBump_second_bound ψ hψ (ψ.smooth.of_le (by simp))
      (cellLeft N ij.1,cellLeft M ij.2) A (W := 1/(N : ℝ)) (H := 1/(M : ℝ))
      (by positivity) (by positivity) hB hC (by simpa only [div_eq_mul_inv,one_mul] using hsize)
      hsecond hDz hDzz u
    simpa only [div_eq_mul_inv,one_mul,inv_inv,mul_one] using hh
  rw [gridBumpSum_verticalSecondDerivative]
  exact sum_disjoint_abs_bound _ hd (by positivity) hb w

#print axioms gridTiles_pairwise_disjoint
#print axioms gridBumpSum_verticalSecondDerivative
#print axioms gridBumpSum_second_bound

end
end RicciVerification.L1Endpoint
