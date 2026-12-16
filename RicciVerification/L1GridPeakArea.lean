module

public import RicciVerification.L1CharacteristicArea
public import RicciVerification.L1GridPeakPatch
public import RicciVerification.L1GridTileMeasure

/-! True quantitative area of actual source peak patches. The actual
rectangle area estimate gives a single-patch lower bound. True tile
separation and finite additivity then handle every finite injective
selection of cells, without an assumed mass or partition property. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

lemma gridPeakPatch_volume_ne_top (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ij : Fin N × Fin M) : (volume : Measure (ℝ × ℝ)) (gridPeakPatch ψ N M ij) ≠ (⊤ : ℝ≥0∞) := by
  apply ne_of_lt
  exact (measure_mono (gridPeakPatch_subset_tile ψ hN hM ij)).trans_lt
    (lt_top_iff_ne_top.mpr (gridTile_volume_ne_top ψ hN hM ij))

/-- Actual positive area of every genuine peak patch, uniformly over
all rows, columns and input source graphs. -/
theorem gridPeakPatch_area_lower (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log 2)
    (ij : Fin N × Fin M) :
    ENNReal.ofReal (1/(288*(N : ℝ)*(M : ℝ))) ≤ (volume : Measure (ℝ × ℝ)) (gridPeakPatch ψ N M ij) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have he : gridPeakPatch ψ N M ij = characteristicRectangle ψ hψ (cellLeft N ij.1)
      ((11/24 : ℝ)*(1/(N : ℝ))) ((13/24 : ℝ)*(1/(N : ℝ)))
      (cellLeft M ij.2+(11/24 : ℝ)*(1/(M : ℝ))) (cellLeft M ij.2+(13/24 : ℝ)*(1/(M : ℝ))) := by
    unfold gridPeakPatch characteristicRectangle
    apply congrArg (fun F : (ℝ × ℝ) → (ℝ × ℝ) => F '' _)
    funext st
    exact congrArg (fun e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) => e st)
      (intrinsicChart_witness_independent ψ ψ.lipschitz hψ (cellLeft N ij.1,0))
  rw [he]
  have hh := characteristicRectangle_area_lower ψ hψ (cellLeft N ij.1)
    ((11/24 : ℝ)*(1/(N : ℝ))) ((13/24 : ℝ)*(1/(N : ℝ)))
    (cellLeft M ij.2+(11/24 : ℝ)*(1/(M : ℝ))) (cellLeft M ij.2+(13/24 : ℝ)*(1/(M : ℝ)))
    (1/(N : ℝ)) (by positivity) (by linarith) (by linarith) (by linarith) hsize
  have hec : (((13/24 : ℝ)*(1/(N : ℝ))-(11/24 : ℝ)*(1/(N : ℝ)))*
      ((cellLeft M ij.2+(13/24 : ℝ)*(1/(M : ℝ)))-(cellLeft M ij.2+(11/24 : ℝ)*(1/(M : ℝ))))/2) =
      1/(288*(N : ℝ)*(M : ℝ)) := by field_simp [hn.ne',hm.ne'] <;> ring
  rwa [hec] at hh

lemma gridPeakPatch_real_area_lower (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log 2)
    (ij : Fin N × Fin M) :
    1/(288*(N : ℝ)*(M : ℝ)) ≤ ((volume : Measure (ℝ × ℝ)) (gridPeakPatch ψ N M ij)).toReal := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hh := ENNReal.toReal_mono (gridPeakPatch_volume_ne_top ψ hN hM ij)
    (gridPeakPatch_area_lower ψ hN hM hψ hsize ij)
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ 1/(288*(N : ℝ)*(M : ℝ)) by positivity)] using hh

/-- Actual total real area of any injectively selected finite family of
peak patches; applies also to the empty family without a nonempty axiom. -/
theorem gridPeakPatch_selection_area_lower (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log 2)
    {ι : Type*} [Fintype ι] (f : ι → Fin N × Fin M) (hinj : Function.Injective f) :
    (Fintype.card ι : ℝ)/(288*(N : ℝ)*(M : ℝ)) ≤
      ((volume : Measure (ℝ × ℝ)) (⋃ i, gridPeakPatch ψ N M (f i))).toReal := by
  classical
  have hd : Pairwise (fun i j : ι => Disjoint (gridPeakPatch ψ N M (f i)) (gridPeakPatch ψ N M (f j))) := by
    intro i j hij
    exact (gridTiles_pairwise_disjoint ψ hN hM (fun he => hij (hinj he))).mono
      (gridPeakPatch_subset_tile ψ hN hM (f i)) (gridPeakPatch_subset_tile ψ hN hM (f j))
  have he := measure_iUnion (μ := (volume : Measure (ℝ × ℝ))) hd
    (fun i => (gridPeakPatch_isOpen ψ N M (f i)).measurableSet)
  rw [tsum_fintype] at he
  rw [he,ENNReal.toReal_sum (fun i _ => gridPeakPatch_volume_ne_top ψ hN hM (f i))]
  calc
    _ = ∑ i : ι, 1/(288*(N : ℝ)*(M : ℝ)) := by simp;ring
    _ ≤ ∑ i : ι, ((volume : Measure (ℝ × ℝ)) (gridPeakPatch ψ N M (f i))).toReal :=
      Finset.sum_le_sum (fun i _ => gridPeakPatch_real_area_lower ψ hN hM hψ hsize (f i))

#print axioms gridPeakPatch_area_lower
#print axioms gridPeakPatch_real_area_lower
#print axioms gridPeakPatch_selection_area_lower

end
end RicciVerification.L1Endpoint
