module

public import RicciVerification.L1GridPeakGap
public import RicciVerification.L1FlowWitness

/-! True positive peak patches of the actual characteristic grid, and
their finite central translates into genuine empty bands. Patches are
actual open chart images, not abstract sets assumed to oscillate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

def gridPeakPatch (ψ : CompactGraph) (N M : ℕ) (ij : Fin N × Fin M) : Set (ℝ × ℝ) :=
  intrinsicChart ψ ψ.lipschitz (cellLeft N ij.1,0) ''
    (Ioo ((11/24 : ℝ)*(1/(N : ℝ))) ((13/24 : ℝ)*(1/(N : ℝ))) ×ˢ
      Ioo (cellLeft M ij.2+(11/24 : ℝ)*(1/(M : ℝ))) (cellLeft M ij.2+(13/24 : ℝ)*(1/(M : ℝ))))

lemma gridPeakPatch_isOpen (ψ : CompactGraph) (N M : ℕ) (ij : Fin N × Fin M) :
    IsOpen (gridPeakPatch ψ N M ij) :=
  (intrinsicChartHomeomorph ψ ψ.lipschitz (cellLeft N ij.1,0)).isOpenMap _
    (isOpen_Ioo.prod isOpen_Ioo)

lemma gridPeakPatch_coordinates (ψ : CompactGraph) (N M : ℕ) (ij : Fin N × Fin M)
    {w : ℝ × ℝ} (hw : w ∈ gridPeakPatch ψ N M ij) :
    w.1-cellLeft N ij.1 ∈ Ioo ((11/24 : ℝ)*(1/(N : ℝ))) ((13/24 : ℝ)*(1/(N : ℝ))) ∧
      characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1) w-cellLeft M ij.2 ∈
        Ioo ((11/24 : ℝ)*(1/(M : ℝ))) ((13/24 : ℝ)*(1/(M : ℝ))) := by
  obtain ⟨st,hst,rfl⟩ := hw
  rw [intrinsicChart_fst,characteristicHeight_apply_chart]
  simp only [zero_add,add_sub_cancel_left]
  exact ⟨hst.1,⟨by linarith [hst.2.1],by linarith [hst.2.2]⟩⟩

lemma gridPeakPatch_subset_tile (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ij : Fin N × Fin M) : gridPeakPatch ψ N M ij ⊆ characteristicTile ψ ψ.lipschitz
      (cellLeft N ij.1) (1/(N : ℝ)) (cellLeft M ij.2) (1/(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  intro w hw
  have hh := gridPeakPatch_coordinates ψ N M ij hw
  apply (mem_characteristicTile ψ ψ.lipschitz _ _ _ _ w).2
  exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩,
    ⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩⟩

lemma gridPeakPatch_nonempty (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ij : Fin N × Fin M) : (gridPeakPatch ψ N M ij).Nonempty := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  refine ⟨intrinsicChart ψ ψ.lipschitz (cellLeft N ij.1,0)
    ((1/(N : ℝ))/2,cellLeft M ij.2+(1/(M : ℝ))/2),?_⟩
  refine ⟨((1/(N : ℝ))/2,cellLeft M ij.2+(1/(M : ℝ))/2),⟨?_,?_⟩,rfl⟩
  · constructor <;> linarith
  · constructor <;> linarith

lemma characteristicHeight_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (x : ℝ) (w : ℝ × ℝ) :
    characteristicHeight ψ hψ x w = characteristicHeight ψ hψ' x w := by
  unfold characteristicHeight
  rw [intrinsicChart_witness_independent ψ hψ hψ' (x,0)]

/-- The actual whole-grid insertion equals its amplitude on every point
of each actual open peak patch. -/
theorem gridPeakPatch_grid_value (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : ℝ} (hA : 0 ≤ A) (ij : Fin N × Fin M) {w : ℝ × ℝ}
    (hw : w ∈ gridPeakPatch ψ N M ij) : gridBumpSum ψ N M A w = A := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have hh := gridPeakPatch_coordinates ψ N M ij hw
  apply gridBumpSum_one_inner ψ hN hM hA ij w
  change (w.1-cellLeft N ij.1)/(1/(N : ℝ)) ∈ Icc (3/8 : ℝ) (5/8) ∧
    (verticalFlow ψ ψ.lipschitz w.1 (cellLeft N ij.1-w.1) w.2-cellLeft M ij.2)/(1/(M : ℝ)) ∈
      Icc (3/8 : ℝ) (5/8)
  rw [←characteristicHeight_eq_verticalFlow]
  exact ⟨⟨(le_div_iff₀ hW).2 (by linarith [hh.1.1]),
      (div_le_iff₀ hW).2 (by linarith [hh.1.2])⟩,
    ⟨(le_div_iff₀ hH).2 (by linarith [hh.2.1]),
      (div_le_iff₀ hH).2 (by linarith [hh.2.2])⟩⟩

/-- A true half-row physical central translation of a true peak patch
lands in an actual empty band of the entire grid. -/
theorem gridPeakPatch_shift_zero (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    (ij : Fin N × Fin M) {w : ℝ × ℝ} (hw : w ∈ gridPeakPatch ψ N M ij) :
    gridBumpSum ψ N M A (w.1,w.2+(1/(M : ℝ))/2) = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have hh := gridPeakPatch_coordinates ψ N M ij hw
  have hx : w.1 ∈ Ioo (cellLeft N ij.1) (cellLeft N ij.1+1/(N : ℝ)) :=
    ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩
  have hs := characteristicHeight_vertical_shift ψ hψ (cellLeft N ij.1) (1/(N : ℝ)) hx hsize
    ((1/(M : ℝ))/2) (by positivity)
  rw [←characteristicHeight_witness_independent ψ ψ.lipschitz hψ _ (w.1,w.2+(1/(M : ℝ))/2),
    ←characteristicHeight_witness_independent ψ ψ.lipschitz hψ _ w] at hs
  apply gridBumpSum_zero_vertical_gap ψ hN hM A ij.1 ij.2 (w.1,w.2+(1/(M : ℝ))/2) hx
  constructor <;> nlinarith [hh.2.1,hh.2.2,hs.1,hs.2]

#print axioms gridPeakPatch_coordinates
#print axioms gridPeakPatch_subset_tile
#print axioms gridPeakPatch_grid_value
#print axioms gridPeakPatch_shift_zero

end
end RicciVerification.L1Endpoint
