module

public import RicciVerification.L1TorusPeakContrast

/-! True peak-to-gap geometry for a whole positive-width band of physical
central shifts. The previously checked characteristic-flow comparison
is applied to each actual shift; no shift-band oscillation is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

theorem gridPeakPatch_band_shift_zero (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    {t : ℝ} (htlo : (2/5 : ℝ)*(1/(M : ℝ)) ≤ t) (hthi : t ≤ (1/(M : ℝ))/2)
    (ij : Fin N × Fin M) {w : ℝ × ℝ} (hw : w ∈ gridPeakPatch ψ N M ij) :
    gridBumpSum ψ N M A (w.1,w.2+t) = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have hh := gridPeakPatch_coordinates ψ N M ij hw
  have hx : w.1 ∈ Ioo (cellLeft N ij.1) (cellLeft N ij.1+1/(N : ℝ)) :=
    ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩
  have hs := characteristicHeight_vertical_shift ψ hψ (cellLeft N ij.1) (1/(N : ℝ)) hx hsize
    (t) (by nlinarith [hH])
  rw [←characteristicHeight_witness_independent ψ ψ.lipschitz hψ _ (w.1,w.2+t),
    ←characteristicHeight_witness_independent ψ ψ.lipschitz hψ _ w] at hs
  apply gridBumpSum_zero_vertical_gap ψ hN hM A ij.1 ij.2 (w.1,w.2+t) hx
  constructor <;> nlinarith [hh.2.1,hh.2.2,hs.1,hs.2,htlo,hthi]

lemma gridPeakPatch_band_shift_height_gap (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    {t : ℝ} (htlo : (2/5 : ℝ)*(1/(M : ℝ)) ≤ t) (hthi : t ≤ (1/(M : ℝ))/2)
    (ij : Fin N × Fin M) {w : ℝ × ℝ} (hw : w ∈ gridPeakPatch ψ N M ij) :
    (3/4 : ℝ)*(1/(M : ℝ)) ≤ characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1)
      (w.1,w.2+t)-cellLeft M ij.2 ∧
    characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1)
      (w.1,w.2+t)-cellLeft M ij.2 ≤ (5/4 : ℝ)*(1/(M : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have hh := gridPeakPatch_coordinates ψ N M ij hw
  have hx : w.1 ∈ Ioo (cellLeft N ij.1) (cellLeft N ij.1+1/(N : ℝ)) :=
    ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩
  have hs := characteristicHeight_vertical_shift ψ hψ (cellLeft N ij.1) (1/(N : ℝ)) hx hsize
    (t) (by nlinarith [hH])
  rw [←characteristicHeight_witness_independent ψ ψ.lipschitz hψ _ (w.1,w.2+t),
    ←characteristicHeight_witness_independent ψ ψ.lipschitz hψ _ w] at hs
  constructor <;> nlinarith [hh.2.1,hh.2.2,hs.1,hs.2,htlo,hthi]


theorem gridPeakPatch_band_shift_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    {t : ℝ} (htlo : (2/5 : ℝ)*(1/(M : ℝ)) ≤ t) (hthi : t ≤ (1/(M : ℝ))/2)
    (ij : Fin N × Fin M) (hrow : ij.2.val+1 < M) {w : ℝ × ℝ}
    (hw : w ∈ gridPeakPatch ψ N M ij) :
    (w.1,w.2+t) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have hunit := (gridTile_subset_unit ψ hN hM ij) ((gridPeakPatch_subset_tile ψ hN hM ij) hw)
  have hx := (mem_characteristicTile ψ ψ.lipschitz _ _ _ _ w).1 ((gridPeakPatch_subset_tile ψ hN hM ij) hw)
  have hg := gridPeakPatch_band_shift_height_gap ψ hN hM hψ hsize htlo hthi ij hw
  have hrowR : (ij.2.val : ℝ)+2 ≤ M := by exact_mod_cast (show ij.2.val+2 ≤ M by omega)
  have htop : cellLeft M ij.2+(5/4 : ℝ)*(1/(M : ℝ)) < 1 := by
    have he : cellLeft M ij.2+(5/4 : ℝ)*(1/(M : ℝ)) = ((ij.2.val : ℝ)+5/4)/(M : ℝ) := by unfold cellLeft;ring
    rw [he]
    exact (div_lt_one hm).2 (by linarith)
  have hz : characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1)
      (w.1,w.2+t) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hg.1,cellLeft_nonneg hM ij.2],by linarith [hg.2]⟩
  have ht := (mem_characteristicTile ψ ψ.lipschitz (cellLeft N ij.1) (1/(N : ℝ)) 0 1
    (w.1,w.2+t)).2 ⟨hx.1,by simpa only [zero_add] using hz⟩
  rw [characteristicTile_full_strip ψ ψ.lipschitz ψ.boundary_zero ψ.boundary_one] at ht
  exact ⟨hunit.1,ht.2⟩


#print axioms gridPeakPatch_band_shift_zero
#print axioms gridPeakPatch_band_shift_height_gap
#print axioms gridPeakPatch_band_shift_unit

end
end RicciVerification.L1Endpoint
