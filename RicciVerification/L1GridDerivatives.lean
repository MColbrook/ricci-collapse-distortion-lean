module

public import RicciVerification.L1GridHeight
public import RicciVerification.L1BumpBounds
public import RicciVerification.L1FlowWitness

/-! Actual derivative bounds of the whole characteristic grid. Disjoint
nonzero supports control the derivative sum independently of the number
of cells. A sharper proved Lipschitz witness is transferred to the same
actual source bump by ODE uniqueness. No recursive derivative estimate
or graph-energy conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sum_disjoint_abs_bound {ι : Type*} [Fintype ι] {X : Type*}
    (f : ι → X → ℝ)
    (hd : Pairwise (fun i j => Disjoint (Function.support (f i)) (Function.support (f j))))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i w, |f i w| ≤ C) (w : X) :
    |∑ i, f i w| ≤ C := by
  classical
  by_cases hh : ∃ i, f i w ≠ 0
  · obtain ⟨i,hi⟩ := hh
    have hz (j : ι) (hji : j ≠ i) : f j w = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hji) hn hi
    have he : (∑ j, f j w) = f i w := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hz j hji
      · intro hn
        exact False.elim (hn (Finset.mem_univ i))
    rw [he]
    exact hb i w
  · have hz (i : ι) : f i w = 0 := by
      by_contra hn
      exact hh ⟨i,hn⟩
    simpa only [hz,Finset.sum_const_zero,abs_zero] using hC

lemma gridBumpSum_directionalDerivative (ψ : CompactGraph) (N M : ℕ) (A : ℝ)
    (w v : ℝ × ℝ) :
    fderiv ℝ (gridBumpSum ψ N M A) w v =
      ∑ ij : Fin N × Fin M, fderiv ℝ (gridBump ψ N M A ij) w v := by
  unfold gridBumpSum
  rw [fderiv_fun_sum (fun ij _ =>
    ((gridBump_contDiff ψ N M A ij).differentiable (by simp)) w)]
  simp

/-- The actual grid insertion's intrinsic derivative is O(A N), with no
factor for the number of cells. -/
theorem gridBumpSum_intrinsic_bound (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (w : ℝ × ℝ) :
    |graphIntrinsicDerivative ψ (gridBumpSum ψ N M A) w| ≤ |A*(N : ℝ)| * C := by
  have hd : Pairwise (fun i j : Fin N × Fin M =>
      Disjoint (Function.support (graphIntrinsicDerivative ψ (gridBump ψ N M A i)))
        (Function.support (graphIntrinsicDerivative ψ (gridBump ψ N M A j)))) := by
    intro i j hij
    exact (gridBump_pairwise_disjoint ψ hN hM A hij).mono
      (graphIntrinsicDerivative_support ψ _ (gridBump_nonneg ψ N M hA i))
      (graphIntrinsicDerivative_support ψ _ (gridBump_nonneg ψ N M hA j))
  have hb (ij : Fin N × Fin M) (u : ℝ × ℝ) :
      |graphIntrinsicDerivative ψ (gridBump ψ N M A ij) u| ≤ |A*(N : ℝ)| * C := by
    have hh := characteristicBump_intrinsic_bound ψ ψ.lipschitz
      (ψ.smooth.of_le (by simp)) (cellLeft N ij.1,cellLeft M ij.2)
      A (1/(N : ℝ)) (1/(M : ℝ)) (baseBumpFunction_contDiff.of_le (by simp)) hβx u
    simpa only [gridBump,div_eq_mul_inv,one_mul,inv_inv] using hh
  unfold graphIntrinsicDerivative
  rw [gridBumpSum_directionalDerivative]
  exact sum_disjoint_abs_bound _ hd (mul_nonneg (abs_nonneg _) hC) hb w

/-- The actual grid insertion's vertical derivative is O(A M), using a
valid quantitative bound for the already constructed input graph. -/
theorem gridBumpSum_vertical_bound (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)/(N : ℝ) ≤ Real.log 2)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (w : ℝ × ℝ) :
    |graphVerticalDerivative (gridBumpSum ψ N M A) w| ≤ 2*|A*(M : ℝ)| * C := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : Pairwise (fun i j : Fin N × Fin M =>
      Disjoint (Function.support (graphVerticalDerivative (gridBump ψ N M A i)))
        (Function.support (graphVerticalDerivative (gridBump ψ N M A j)))) := by
    intro i j hij
    exact (gridBump_pairwise_disjoint ψ hN hM A hij).mono
      (graphVerticalDerivative_support _ (gridBump_nonneg ψ N M hA i))
      (graphVerticalDerivative_support _ (gridBump_nonneg ψ N M hA j))
  have hb (ij : Fin N × Fin M) (u : ℝ × ℝ) :
      |graphVerticalDerivative (gridBump ψ N M A ij) u| ≤ 2*|A*(M : ℝ)| * C := by
    have he := characteristicBump_witness_independent ψ ψ.lipschitz hψ
      (cellLeft N ij.1,cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ)) baseBumpFunction
    unfold gridBump
    rw [he]
    have hh := characteristicBump_vertical_bound ψ hψ (ψ.smooth.of_le (by simp))
      (cellLeft N ij.1,cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ)) hA
      (by positivity) (by positivity) (by simpa only [div_eq_mul_inv,one_mul] using hsize)
      (baseBumpFunction_contDiff.of_le (by simp)) (fun v => (baseBumpFunction_mem v).1)
      baseBumpFunction_support hβz u
    simpa only [div_eq_mul_inv,one_mul,inv_inv] using hh
  unfold graphVerticalDerivative
  rw [gridBumpSum_directionalDerivative]
  exact sum_disjoint_abs_bound _ hd (by positivity) hb w

#print axioms gridBumpSum_directionalDerivative
#print axioms gridBumpSum_intrinsic_bound
#print axioms gridBumpSum_vertical_bound

end
end RicciVerification.L1Endpoint
