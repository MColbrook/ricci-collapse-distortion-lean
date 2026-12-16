module

public import RicciVerification.L1GridSecondDerivative
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! Actual measurable source tiles and their total Euclidean area.
The true characteristic tiles are disjoint open sets inside the unit
square; finite additivity therefore bounds their total measure by1.
No change-of-variables or prescribed Jacobian-area formula is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped NNReal ContDiff BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

abbrev gridTile (ψ : CompactGraph) (N M : ℕ) (ij : Fin N × Fin M) : Set (ℝ × ℝ) :=
  characteristicTile ψ ψ.lipschitz (cellLeft N ij.1) (1/(N : ℝ))
    (cellLeft M ij.2) (1/(M : ℝ))

lemma gridTile_subset_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ij : Fin N × Fin M) : gridTile ψ N M ij ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro w hw
  obtain ⟨st,hst,rfl⟩ := hw
  have hz : st.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (cellLeft_nonneg hM ij.2) hst.2.1,
      lt_of_lt_of_le hst.2.2 (cellRight_le_one hM ij.2)⟩
  constructor
  · rw [intrinsicChart_fst]
    exact ⟨by linarith [cellLeft_nonneg hN ij.1,hst.1.1],
      by linarith [cellRight_le_one hN ij.1,hst.1.2]⟩
  · simpa only [intrinsicChart,zero_add] using intrinsicFlow_preserves_strip ψ ψ.lipschitz
      ψ.boundary_zero ψ.boundary_one (cellLeft N ij.1) st.2 st.1 hz

lemma gridTile_isOpen (ψ : CompactGraph) (N M : ℕ) (ij : Fin N × Fin M) :
    IsOpen (gridTile ψ N M ij) :=
  (intrinsicChartHomeomorph ψ ψ.lipschitz (cellLeft N ij.1,0)).isOpenMap _
    (isOpen_Ioo.prod isOpen_Ioo)

lemma gridTile_measurable (ψ : CompactGraph) (N M : ℕ) (ij : Fin N × Fin M) :
    MeasurableSet (gridTile ψ N M ij) := (gridTile_isOpen ψ N M ij).measurableSet

lemma plane_unit_square_volume : (volume : Measure (ℝ × ℝ))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  norm_num

lemma gridTile_volume_ne_top (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ij : Fin N × Fin M) : (volume : Measure (ℝ × ℝ)) (gridTile ψ N M ij) ≠ (⊤ : ℝ≥0∞) := by
  apply ne_of_lt
  calc
    _ ≤ volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := measure_mono (gridTile_subset_unit ψ hN hM ij)
    _ = 1 := plane_unit_square_volume
    _ < (⊤ : ℝ≥0∞) := by simp

/-- Actual total tile area, independent of the number and aspect ratio
of cells and of the graph's characteristic distortion. -/
theorem gridTile_volume_sum (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (∑ ij : Fin N × Fin M, (volume : Measure (ℝ × ℝ)) (gridTile ψ N M ij)) ≤ 1 := by
  classical
  have hd : Pairwise (fun i j : Fin N × Fin M => Disjoint (gridTile ψ N M i) (gridTile ψ N M j)) :=
    gridTiles_pairwise_disjoint ψ hN hM
  have he := measure_iUnion (μ := (volume : Measure (ℝ × ℝ))) hd (gridTile_measurable ψ N M)
  rw [tsum_fintype] at he
  rw [←he]
  calc
    _ ≤ volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      measure_mono (iUnion_subset (gridTile_subset_unit ψ hN hM))
    _ = 1 := plane_unit_square_volume

/-- The same genuine finite area bound for real-valued integrals. -/
theorem gridTile_real_volume_sum (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (∑ ij : Fin N × Fin M, ((volume : Measure (ℝ × ℝ)) (gridTile ψ N M ij)).toReal) ≤ 1 := by
  have hh := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (gridTile_volume_sum ψ hN hM)
  rw [ENNReal.toReal_sum (fun ij _ => gridTile_volume_ne_top ψ hN hM ij)] at hh
  simpa only [ENNReal.toReal_one] using hh

#print axioms gridTile_subset_unit
#print axioms gridTile_measurable
#print axioms gridTile_volume_sum
#print axioms gridTile_real_volume_sum

end
end RicciVerification.L1Endpoint
