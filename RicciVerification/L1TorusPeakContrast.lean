module

public import RicciVerification.L1SourceCentralContrast
public import RicciVerification.L1GraphPeriodization
public import RicciVerification.L1GridTileMeasure

/-! True peak translates that stay in the actual fundamental square.
Discarding only the last row avoids any period-wrap ambiguity. The real
source contrast therefore passes exactly to the actual torus graph. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma gridPeakPatch_shift_height_gap (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    (ij : Fin N × Fin M) {w : ℝ × ℝ} (hw : w ∈ gridPeakPatch ψ N M ij) :
    (3/4 : ℝ)*(1/(M : ℝ)) ≤ characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1)
      (w.1,w.2+(1/(M : ℝ))/2)-cellLeft M ij.2 ∧
    characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1)
      (w.1,w.2+(1/(M : ℝ))/2)-cellLeft M ij.2 ≤ (5/4 : ℝ)*(1/(M : ℝ)) := by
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
  constructor <;> nlinarith [hh.2.1,hh.2.2,hs.1,hs.2]

/-- True translated peak points remain in the open unit square whenever
the actual row is not the last one. -/
theorem gridPeakPatch_shift_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ))
    (ij : Fin N × Fin M) (hrow : ij.2.val+1 < M) {w : ℝ × ℝ}
    (hw : w ∈ gridPeakPatch ψ N M ij) :
    (w.1,w.2+(1/(M : ℝ))/2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have hunit := (gridTile_subset_unit ψ hN hM ij) ((gridPeakPatch_subset_tile ψ hN hM ij) hw)
  have hx := (mem_characteristicTile ψ ψ.lipschitz _ _ _ _ w).1 ((gridPeakPatch_subset_tile ψ hN hM ij) hw)
  have hg := gridPeakPatch_shift_height_gap ψ hN hM hψ hsize ij hw
  have hrowR : (ij.2.val : ℝ)+2 ≤ M := by exact_mod_cast (show ij.2.val+2 ≤ M by omega)
  have htop : cellLeft M ij.2+(5/4 : ℝ)*(1/(M : ℝ)) < 1 := by
    have he : cellLeft M ij.2+(5/4 : ℝ)*(1/(M : ℝ)) = ((ij.2.val : ℝ)+5/4)/(M : ℝ) := by unfold cellLeft;ring
    rw [he]
    exact (div_lt_one hm).2 (by linarith)
  have hz : characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1)
      (w.1,w.2+(1/(M : ℝ))/2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hg.1,cellLeft_nonneg hM ij.2],by linarith [hg.2]⟩
  have ht := (mem_characteristicTile ψ ψ.lipschitz (cellLeft N ij.1) (1/(N : ℝ)) 0 1
    (w.1,w.2+(1/(M : ℝ))/2)).2 ⟨hx.1,by simpa only [zero_add] using hz⟩
  rw [characteristicTile_full_strip ψ ψ.lipschitz ψ.boundary_zero ψ.boundary_one] at ht
  exact ⟨hunit.1,ht.2⟩

/-- Actual source central contrast on the actual torus graph, with both
real representatives proved to stay in its true fundamental square. -/
theorem sourceTorusGraph_peak_contrast (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2)
    (hsmall : 14*C/(ρ : ℝ) ≤ Real.log (4/3 : ℝ)) (hlarge : 14*C+8 ≤ (ρ : ℝ))
    {i n : ℕ} (hin : i+1 ≤ n) (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i)))
    (hrow : ij.2.val+1 < α^2*ρ^(2*i)) {w : ℝ × ℝ}
    (hw : w ∈ gridPeakPatch (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i)) ij) :
    (1/2 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
      torusGraph (sourceGraph α ρ hα hρ n) ((w.1 : PeriodCircle),(w.2 : PeriodCircle))-
        torusGraph (sourceGraph α ρ hα hρ n)
          ((w.1 : PeriodCircle),((w.2+(1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2 : ℝ) : PeriodCircle)) := by
  let ψ := sourceGraph α ρ hα hρ i
  let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
  have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hsize : (K : ℝ)*(1/((ρ^i : ℕ) : ℝ)) ≤ Real.log (4/3 : ℝ) := by
    rw [mul_one_div,Nat.cast_pow]
    change sourceLipScale C ρ i/(ρ : ℝ)^i ≤ _
    rw [sourceLipScale_div C hρ]
    exact hsmall
  have hwunit := (gridTile_subset_unit ψ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) ij)
    ((gridPeakPatch_subset_tile ψ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) ij) hw)
  have hvunit := gridPeakPatch_shift_unit ψ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i)))
    (K := K) hψ hsize ij hrow hw
  have hwu : w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨hwunit.1.1.le,hwunit.1.2.le⟩,⟨hwunit.2.1.le,hwunit.2.2.le⟩⟩
  have hvu : (w.1,w.2+(1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨hvunit.1.1.le,hvunit.1.2.le⟩,⟨hvunit.2.1.le,hvunit.2.2.le⟩⟩
  rw [torusGraph_coe,torusGraph_coe,graphPeriodize_eq_unit _ hwu,graphPeriodize_eq_unit _ hvu]
  exact sourceGraph_peak_central_contrast C hC hβx hβz α ρ hα hρ hρ2 hscale hsmall hlarge hin ij hw

#print axioms gridPeakPatch_shift_unit
#print axioms sourceTorusGraph_peak_contrast

end
end RicciVerification.L1Endpoint
