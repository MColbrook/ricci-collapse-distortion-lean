module

public import RicciVerification.L1BumpMixedDerivative
public import RicciVerification.L1GridSecondDerivative
public import RicciVerification.L1SourceDerivative

/-! Genuine grid and source mixed jets. Actual directional derivative
linearity, C1 regularity, true tile disjointness and witness independence
transfer the exact single-bump mixed derivative to the actual grid. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graphIntrinsicDerivative_contDiff_one (ψ f : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (graphIntrinsicDerivative ψ f) := by
  change ContDiff ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ f q ((1 : ℝ),-ψ q))
  exact (hf.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk (contDiff_const.prodMk hψ.neg))

lemma gridBump_mixed_support_tile (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) :
    Function.support (graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBump ψ N M A ij))) ⊆
      characteristicTile ψ ψ.lipschitz (cellLeft N ij.1) (1/(N : ℝ))
        (cellLeft M ij.2) (1/(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  exact baseCharacteristicBump_mixed_support_tile ψ ψ.lipschitz
    (ψ.smooth.of_le (by simp)) (cellLeft N ij.1,cellLeft M ij.2) A (by positivity) (by positivity)

lemma gridBumpSum_verticalIntrinsicDerivative (ψ : CompactGraph) (N M : ℕ) (A : ℝ) (w : ℝ × ℝ) :
    graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBumpSum ψ N M A)) w =
      ∑ ij : Fin N × Fin M, graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBump ψ N M A ij)) w := by
  have he : graphIntrinsicDerivative ψ (gridBumpSum ψ N M A) =
      fun q => ∑ ij : Fin N × Fin M, graphIntrinsicDerivative ψ (gridBump ψ N M A ij) q := by
    funext q
    exact gridBumpSum_directionalDerivative ψ N M A q (intrinsicField ψ q)
  rw [he]
  change (fderiv ℝ (fun q => ∑ ij : Fin N × Fin M,
      graphIntrinsicDerivative ψ (gridBump ψ N M A ij) q) w) ((0 : ℝ),1) = _
  rw [fderiv_fun_sum (fun ij _ =>
    (graphIntrinsicDerivative_contDiff_one ψ _ (ψ.smooth.of_le (by simp))
      ((gridBump_contDiff ψ N M A ij).of_le (by simp))).differentiable (by norm_num) w)]
  simp only [graphVerticalDerivative]
  simp

/-- Actual whole-grid mixed partial bound2|ANM|C. -/
theorem gridBumpSum_mixed_bound (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (A : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)/(N : ℝ) ≤ Real.log 2)
    (hsecond : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C) (w : ℝ × ℝ) :
    |graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBumpSum ψ N M A)) w| ≤
      2*|A*(N : ℝ)*(M : ℝ)| * C := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : Pairwise (fun i j : Fin N × Fin M =>
      Disjoint (Function.support (graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBump ψ N M A i))))
        (Function.support (graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBump ψ N M A j))))) := by
    intro i j hij
    exact (gridTiles_pairwise_disjoint ψ hN hM hij).mono
      (gridBump_mixed_support_tile ψ hN hM A i) (gridBump_mixed_support_tile ψ hN hM A j)
  have hb (ij : Fin N × Fin M) (u : ℝ × ℝ) :
      |graphVerticalDerivative (graphIntrinsicDerivative ψ (gridBump ψ N M A ij)) u| ≤
        2*|A*(N : ℝ)*(M : ℝ)| * C := by
    have he := characteristicBump_witness_independent ψ ψ.lipschitz hψ
      (cellLeft N ij.1,cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ)) baseBumpFunction
    unfold gridBump
    rw [he]
    have hh := baseCharacteristicBump_mixed_bound ψ hψ (ψ.smooth.of_le (by simp))
      (cellLeft N ij.1,cellLeft M ij.2) A (W := 1/(N : ℝ)) (H := 1/(M : ℝ))
      (by positivity) (by positivity) hC (by simpa only [div_eq_mul_inv,one_mul] using hsize) hsecond u
    have heq : A/((1/(N : ℝ))*(1/(M : ℝ))) = A*(N : ℝ)*(M : ℝ) := by
      field_simp [hn.ne',hm.ne'] <;> ring
    simpa only [heq] using hh
  rw [gridBumpSum_verticalIntrinsicDerivative]
  exact sum_disjoint_abs_bound _ hd (by positivity) hb w

/-- The actual source-grid mixed partial has scale rho^(2i), with no
alpha, stage-count, or grid-cardinality factor. -/
theorem sourceGrid_mixed_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hsecond : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (gridBumpSum (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
        (1/((α : ℝ)^2*(ρ : ℝ)^i)))) q| ≤ 2*C*(ρ : ℝ)^(2*i) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
  have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hsize : (K : ℝ)/((ρ^i : ℕ) : ℝ) ≤ Real.log 2 := by
    rw [Nat.cast_pow]
    change sourceLipScale C ρ i/(ρ : ℝ)^i ≤ _
    rw [sourceLipScale_div C hρ]
    exact hscale
  have hh := gridBumpSum_mixed_bound (sourceGraph α ρ hα hρ i)
    (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i)))
    (1/((α : ℝ)^2*(ρ : ℝ)^i)) hC (K := K) hψ hsize hsecond q
  have he : (1/((α : ℝ)^2*(ρ : ℝ)^i))*((ρ^i : ℕ) : ℝ)*((α^2*ρ^(2*i) : ℕ) : ℝ) =
      (ρ : ℝ)^(2*i) := by
    push_cast
    field_simp [ha.ne',hr.ne'] <;> ring
  rw [he,abs_of_nonneg (show 0 ≤ (ρ : ℝ)^(2*i) by positivity)] at hh
  nlinarith only [hh]

#print axioms graphIntrinsicDerivative_contDiff_one
#print axioms gridBumpSum_verticalIntrinsicDerivative
#print axioms gridBumpSum_mixed_bound
#print axioms sourceGrid_mixed_bound

end
end RicciVerification.L1Endpoint
