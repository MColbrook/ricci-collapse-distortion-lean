module

public import RicciVerification.L1GridPeakArea
public import RicciVerification.L1TorusPeakContrast

/-! Actual positive-area peak union after discarding only the last
vertical row. Exact finite cardinality and actual disjoint patch areas
retain a uniform positive mass; all translated points stay in the true
fundamental unit square. No periodic central estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

def nonlastPeakIndex (N M : ℕ) (ij : Fin N × Fin (M-1)) : Fin N × Fin M :=
  (ij.1,Fin.castLE (Nat.sub_le M 1) ij.2)

lemma nonlastPeakIndex_injective (N M : ℕ) : Function.Injective (nonlastPeakIndex N M) := by
  intro i j hij
  apply Prod.ext
  · exact congrArg (fun q : Fin N × Fin M => q.1) hij
  · apply Fin.ext
    exact congrArg (fun q : Fin N × Fin M => q.2.val) hij

lemma nonlastPeakIndex_row (N M : ℕ) (ij : Fin N × Fin (M-1)) :
    (nonlastPeakIndex N M ij).2.val+1 < M := by
  change ij.2.val+1 < M
  have hh := ij.2.isLt
  omega

def gridNonlastPeakUnion (ψ : CompactGraph) (N M : ℕ) : Set (ℝ × ℝ) :=
  ⋃ ij : Fin N × Fin (M-1), gridPeakPatch ψ N M (nonlastPeakIndex N M ij)

lemma gridNonlastPeakUnion_measurable (ψ : CompactGraph) (N M : ℕ) :
    MeasurableSet (gridNonlastPeakUnion ψ N M) :=
  MeasurableSet.iUnion (fun ij => (gridPeakPatch_isOpen ψ N M (nonlastPeakIndex N M ij)).measurableSet)

lemma gridNonlastPeakUnion_subset_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    gridNonlastPeakUnion ψ N M ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  iUnion_subset (fun ij => (gridPeakPatch_subset_tile ψ hN hM (nonlastPeakIndex N M ij)).trans
    (gridTile_subset_unit ψ hN hM (nonlastPeakIndex N M ij)))

/-- Genuine positive real area after removing the last row, including
all boundary cases of the finite cardinal arithmetic. -/
theorem gridNonlastPeakUnion_area_lower (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log 2) :
    (1/576 : ℝ) ≤ ((volume : Measure (ℝ × ℝ)) (gridNonlastPeakUnion ψ N M)).toReal := by
  have hM0 : 0 < M := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hh := gridPeakPatch_selection_area_lower ψ hN hM0 hψ hsize
    (nonlastPeakIndex N M) (nonlastPeakIndex_injective N M)
  have he : (Fintype.card (Fin N × Fin (M-1)) : ℝ)/(288*(N : ℝ)*(M : ℝ)) =
      ((N : ℝ)*((M : ℝ)-1))/(288*(N : ℝ)*(M : ℝ)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ M by omega),Nat.cast_one]
  rw [he] at hh
  have hden : 0 < 288*(N : ℝ)*(M : ℝ) := by positivity
  have hfrac : (1/576 : ℝ) ≤ ((N : ℝ)*((M : ℝ)-1))/(288*(N : ℝ)*(M : ℝ)) := by
    apply (le_div_iff₀ hden).2
    nlinarith [mul_nonneg hn.le (show 0 ≤ (M : ℝ)-2 by linarith)]
  exact hfrac.trans hh

/-- Every retained actual peak and its actual half-row central translate
are in the true open unit square, so the real and torus graph values agree. -/
theorem gridNonlastPeakUnion_shift_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    {w : ℝ × ℝ} (hw : w ∈ gridNonlastPeakUnion ψ N M) :
    (w.1,w.2+(1/(M : ℝ))/2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  obtain ⟨ij,hij⟩ := Set.mem_iUnion.mp hw
  exact gridPeakPatch_shift_unit ψ hN hM hψ hsize (nonlastPeakIndex N M ij)
    (nonlastPeakIndex_row N M ij) hij

#print axioms nonlastPeakIndex_injective
#print axioms gridNonlastPeakUnion_area_lower
#print axioms gridNonlastPeakUnion_shift_unit

end
end RicciVerification.L1Endpoint
