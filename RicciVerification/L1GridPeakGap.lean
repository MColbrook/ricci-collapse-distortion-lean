module

public import RicciVerification.L1BumpSecondBounds
public import RicciVerification.L1GraphPeak
public import RicciVerification.L1CentralHeightShift

/-! Genuine peak and empty vertical bands of the concrete source grid.
The bump is identically1 on an actual inner rectangle and vanishes
outside its actual middle-half support. Exact integer row separation
then gives a true empty band between adjacent rows of the whole grid. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma baseBumpFunction_one_inner {q : ℝ × ℝ}
    (hq : q ∈ Icc (3/8 : ℝ) (5/8) ×ˢ Icc (3/8 : ℝ) (5/8)) : baseBumpFunction q = 1 := by
  apply baseBump.one_of_mem_closedBall
  simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,baseBump]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hq.1.1,hq.1.2,hq.2.1,hq.2.2]

lemma baseBumpFunction_support_middle : Function.support baseBumpFunction ⊆
    Ioo (1/4 : ℝ) (3/4) ×ˢ Ioo (1/4 : ℝ) (3/4) := by
  intro q hq
  change q ∈ Function.support (fun q : ℝ × ℝ => baseBump q) at hq
  rw [baseBump.support_eq] at hq
  have hh : |q.1-1/2| < 1/4 ∧ |q.2-1/2| < 1/4 := by
    simpa only [mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,baseBump] using hq
  rcases abs_lt.mp hh.1 with ⟨h1,h2⟩
  rcases abs_lt.mp hh.2 with ⟨h3,h4⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma characteristicBump_apply_inverseCoordinates (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (A W H : ℝ) (β : ℝ × ℝ → ℝ) (w : ℝ × ℝ) :
    characteristicBump ψ hψ q A W H β w = A*β (inverseBumpCoordinates ψ hψ q W H w) := by
  unfold characteristicBump
  rw [intrinsicChart_inverse_mk]
  rfl

lemma gridBump_nonzero_middle (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) (w : ℝ × ℝ) (hw : gridBump ψ N M A ij w ≠ 0) :
    w.1 ∈ Ioo (cellLeft N ij.1+(1/4 : ℝ)*(1/(N : ℝ))) (cellLeft N ij.1+(3/4 : ℝ)*(1/(N : ℝ))) ∧
      characteristicHeight ψ ψ.lipschitz (cellLeft N ij.1) w ∈
        Ioo (cellLeft M ij.2+(1/4 : ℝ)*(1/(M : ℝ))) (cellLeft M ij.2+(3/4 : ℝ)*(1/(M : ℝ))) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  change characteristicBump ψ ψ.lipschitz (cellLeft N ij.1,cellLeft M ij.2)
    A (1/(N : ℝ)) (1/(M : ℝ)) baseBumpFunction w ≠ 0 at hw
  rw [characteristicBump_apply_inverseCoordinates] at hw
  have hh := baseBumpFunction_support_middle (mul_ne_zero_iff.mp hw).2
  simp only [inverseBumpCoordinates] at hh
  rw [←characteristicHeight_eq_verticalFlow] at hh
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  have hH : (0 : ℝ) < 1/(M : ℝ) := by positivity
  have h1 := (lt_div_iff₀ hW).mp hh.1.1
  have h2 := (div_lt_iff₀ hW).mp hh.1.2
  have h3 := (lt_div_iff₀ hH).mp hh.2.1
  have h4 := (div_lt_iff₀ hH).mp hh.2.2
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- A real point in one actual inner bump rectangle realizes the exact
amplitude of the whole genuine grid insertion. -/
theorem gridBumpSum_one_inner (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : ℝ} (hA : 0 ≤ A) (ij : Fin N × Fin M) (w : ℝ × ℝ)
    (hw : inverseBumpCoordinates ψ ψ.lipschitz (cellLeft N ij.1,cellLeft M ij.2)
      (1/(N : ℝ)) (1/(M : ℝ)) w ∈ Icc (3/8 : ℝ) (5/8) ×ˢ Icc (3/8 : ℝ) (5/8)) :
    gridBumpSum ψ N M A w = A := by
  have hb : gridBump ψ N M A ij w = A := by
    unfold gridBump
    rw [characteristicBump_apply_inverseCoordinates,baseBumpFunction_one_inner hw,mul_one]
  have hlo : A ≤ gridBumpSum ψ N M A w := by
    calc
      A = gridBump ψ N M A ij w := hb.symm
      _ ≤ ∑ kl : Fin N × Fin M, gridBump ψ N M A kl w :=
        Finset.single_le_sum (fun kl _ => gridBump_nonneg ψ N M hA kl w) (Finset.mem_univ ij)
  exact le_antisymm ((le_abs_self _).trans (gridBumpSum_height ψ hN hM hA w)) hlo

/-- The actual whole grid vanishes on the true gap following any row,
including the last row, for every real amplitude and every initial graph. -/
theorem gridBumpSum_zero_vertical_gap (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (i : Fin N) (j : Fin M) (w : ℝ × ℝ)
    (hx : w.1 ∈ Ioo (cellLeft N i) (cellLeft N i+1/(N : ℝ)))
    (hz : (3/4 : ℝ)*(1/(M : ℝ)) ≤ characteristicHeight ψ ψ.lipschitz (cellLeft N i) w-cellLeft M j ∧
      characteristicHeight ψ ψ.lipschitz (cellLeft N i) w-cellLeft M j ≤ (5/4 : ℝ)*(1/(M : ℝ))) :
    gridBumpSum ψ N M A w = 0 := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hW : (0 : ℝ) < 1/(N : ℝ) := by positivity
  unfold gridBumpSum
  apply Finset.sum_eq_zero
  rintro ⟨k,l⟩ _
  by_contra hb
  have hh := gridBump_nonzero_middle ψ hN hM A (k,l) w hb
  have hk : k = i := by
    by_contra hki
    have hxk : w.1 ∈ Ioo (cellLeft N k) (cellLeft N k+1/(N : ℝ)) :=
      ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩
    rcases lt_or_gt_of_ne hki with hk | hk
    · have hsep := cellRight_le_next hN hk
      linarith [hx.1,hxk.2]
    · have hsep := cellRight_le_next hN hk
      linarith [hx.2,hxk.1]
  subst k
  by_cases hlj : l ≤ j
  · have hleft : cellLeft M l ≤ cellLeft M j := by
      unfold cellLeft
      apply (div_le_div_iff_of_pos_right hm).2
      exact_mod_cast hlj
    linarith [hh.2.2,hz.1]
  · have hsep := cellRight_le_next hM (lt_of_not_ge hlj)
    linarith [hh.2.1,hz.2]

#print axioms baseBumpFunction_one_inner
#print axioms baseBumpFunction_support_middle
#print axioms gridBumpSum_one_inner
#print axioms gridBumpSum_zero_vertical_gap

end
end RicciVerification.L1Endpoint
