module

public import RicciVerification.L1PeakShiftBand
public import RicciVerification.L1SourceCentralContrast

/-! True later-source and actual-torus central contrast for every shift
in [2H/5,H/2]. Actual old-stage variation and all actual later tails are
discharged uniformly; the interval has positive width at every scale. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceGraph_band_variation (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hthi : t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) (q : ℝ × ℝ) :
    |sourceGraph α ρ hα hρ i (q.1,q.2+t)-sourceGraph α ρ hα hρ i q| ≤
      (7*C/(ρ : ℝ))*(1/((α : ℝ)^2*(ρ : ℝ)^i)) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hh := graph_function_vertical_variation (sourceGraph α ρ hα hρ i)
    ((sourceGraph α ρ hα hρ i).smooth.differentiable (by simp))
    (sourceGraph_verticalDerivative_lipScale_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i)
    q.1 (q.2+t) q.2
  simp only [add_sub_cancel_left,abs_of_nonneg ht] at hh
  have he : sourceLipScale C ρ i*((1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) =
      (7*C/(ρ : ℝ))*(1/((α : ℝ)^2*(ρ : ℝ)^i)) := by
    unfold sourceLipScale
    push_cast
    rw [show 2*i = i+i by omega,pow_add]
    field_simp [ha.ne',hr.ne'] <;> ring
  calc
    _ ≤ sourceLipScale C ρ i*t := hh
    _ ≤ sourceLipScale C ρ i*((1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) :=
      mul_le_mul_of_nonneg_left hthi (sourceLipScale_nonneg hC ρ i)
    _ = _ := he


theorem sourceGraph_peak_central_band_contrast (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2)
    (hsmall : 14*C/(ρ : ℝ) ≤ Real.log (4/3 : ℝ)) (hlarge : 14*C+8 ≤ (ρ : ℝ))
    {i n : ℕ} (hin : i+1 ≤ n) {t : ℝ}
    (htlo : (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ t)
    (hthi : t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i)))
    {w : ℝ × ℝ} (hw : w ∈ gridPeakPatch (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i)) ij) :
    (1/2 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
      sourceGraph α ρ hα hρ n w-
        sourceGraph α ρ hα hρ n (w.1,w.2+t) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let ψ := sourceGraph α ρ hα hρ i
  let N := ρ^i
  let M := α^2*ρ^(2*i)
  let A : ℝ := 1/((α : ℝ)^2*(ρ : ℝ)^i)
  let v : ℝ × ℝ := (w.1,w.2+t)
  let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
  have hN : 0 < N := pow_pos hρ i
  have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log (4/3 : ℝ) := by
    rw [mul_one_div]
    change sourceLipScale C ρ i/((ρ^i : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow,sourceLipScale_div C hρ]
    exact hsmall
  have hp := gridPeakPatch_grid_value ψ hN hM hA ij hw
  have hz := gridPeakPatch_band_shift_zero ψ hN hM A (K := K) hψ hsize htlo hthi ij hw
  have ht : 0 ≤ t := by
    have hp : (0 : ℝ) < 1/((α^2*ρ^(2*i) : ℕ) : ℝ) := by positivity
    nlinarith [htlo]
  have hold := sourceGraph_band_variation C hC hβx hβz α ρ hα hρ hρ2 hscale i
    ht hthi w
  have hwTail := sourceGraph_height_difference α ρ hα hρ hρ2 hin w
  have hvTail := sourceGraph_height_difference α ρ hα hρ hρ2 hin v
  have hwStep := sourceGraph_succ α ρ hα hρ i w
  have hvStep := sourceGraph_succ α ρ hα hρ i v
  change sourceGraph α ρ hα hρ (i+1) w = ψ w+gridBumpSum ψ N M A w at hwStep
  change sourceGraph α ρ hα hρ (i+1) v = ψ v+gridBumpSum ψ N M A v at hvStep
  rw [hp] at hwStep
  rw [hz] at hvStep
  have hcost : ((7*C+4)/(ρ : ℝ))*A ≤ (1/2 : ℝ)*A :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).2 (by linarith)) hA
  have htail : 2*(2/((α : ℝ)^2*(ρ : ℝ)^(i+1))) = (4/(ρ : ℝ))*A := by
    dsimp [A]
    rw [pow_succ]
    field_simp [ha.ne',hr.ne'] <;> ring
  have hlow := (abs_le.mp hwTail).1
  have hupp := (abs_le.mp hvTail).2
  have hold' := (le_abs_self _).trans hold
  change ψ v-ψ w ≤ (7*C/(ρ : ℝ))*A at hold'
  change (1/2 : ℝ)*A ≤ sourceGraph α ρ hα hρ n w-sourceGraph α ρ hα hρ n v
  have hsumcost : (7*C/(ρ : ℝ))*A+2*(2/((α : ℝ)^2*(ρ : ℝ)^(i+1))) =
      ((7*C+4)/(ρ : ℝ))*A := by rw [htail];ring
  have hsafe := hsumcost.trans_le hcost
  linarith only [hlow,hupp,hold',hwStep,hvStep,hsafe]

theorem sourceTorusGraph_peak_band_contrast (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2)
    (hsmall : 14*C/(ρ : ℝ) ≤ Real.log (4/3 : ℝ)) (hlarge : 14*C+8 ≤ (ρ : ℝ))
    {i n : ℕ} (hin : i+1 ≤ n) {t : ℝ}
    (htlo : (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ t)
    (hthi : t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i)))
    (hrow : ij.2.val+1 < α^2*ρ^(2*i)) {w : ℝ × ℝ}
    (hw : w ∈ gridPeakPatch (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i)) ij) :
    (1/2 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
      torusGraph (sourceGraph α ρ hα hρ n) ((w.1 : PeriodCircle),(w.2 : PeriodCircle))-
        torusGraph (sourceGraph α ρ hα hρ n)
          ((w.1 : PeriodCircle),((w.2+t : ℝ) : PeriodCircle)) := by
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
  have hvunit := gridPeakPatch_band_shift_unit ψ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i)))
    (K := K) hψ hsize htlo hthi ij hrow hw
  have hwu : w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨hwunit.1.1.le,hwunit.1.2.le⟩,⟨hwunit.2.1.le,hwunit.2.2.le⟩⟩
  have hvu : (w.1,w.2+t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨hvunit.1.1.le,hvunit.1.2.le⟩,⟨hvunit.2.1.le,hvunit.2.2.le⟩⟩
  rw [torusGraph_coe,torusGraph_coe,graphPeriodize_eq_unit _ hwu,graphPeriodize_eq_unit _ hvu]
  exact sourceGraph_peak_central_band_contrast C hC hβx hβz α ρ hα hρ hρ2 hscale hsmall hlarge hin htlo hthi ij hw

#print axioms sourceGraph_band_variation
#print axioms sourceGraph_peak_central_band_contrast
#print axioms sourceTorusGraph_peak_band_contrast

end
end RicciVerification.L1Endpoint
