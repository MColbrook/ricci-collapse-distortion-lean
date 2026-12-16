module

public import RicciVerification.L1GridDerivatives
public import RicciVerification.L1AdaptedNorm
public import RicciVerification.L1SourceHeight

/-! Quantitative first derivatives of the genuine recursively constructed
Naor--Young source graph. The induction obtains actual Frechet derivative
bounds, uses the canonical mean value theorem for the flow witness, and
then applies the proved grid estimates. No recursive derivative bound is
stored in the graph record or assumed as a construction hypothesis. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- An explicit quantitative bound, independent of α. -/
def sourceLipScale (C : ℝ) (ρ i : ℕ) : ℝ := 14*C*(ρ : ℝ)^i/(ρ : ℝ)

lemma sourceLipScale_nonneg {C : ℝ} (hC : 0 ≤ C) (ρ i : ℕ) :
    0 ≤ sourceLipScale C ρ i := by unfold sourceLipScale;positivity

lemma sourceLipScale_div (C : ℝ) {ρ : ℕ} (hρ : 0 < ρ) (i : ℕ) :
    sourceLipScale C ρ i/(ρ : ℝ)^i = 14*C/(ρ : ℝ) := by
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  unfold sourceLipScale
  field_simp

/-- Genuine actual derivative and Lipschitz induction for all finite
stages, every integer α≥1, and any fixed sufficiently large integer ρ. -/
theorem sourceGraph_fderiv_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    ‖fderiv ℝ (sourceGraph α ρ hα hρ i) q‖ ≤ sourceLipScale C ρ i := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have ha1 : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hden : 1 ≤ (α : ℝ)^2 := by nlinarith
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hr2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
  induction i generalizing q with
  | zero =>
    change ‖fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) q‖ ≤ sourceLipScale C ρ 0
    simpa only [fderiv_const_apply,norm_zero] using sourceLipScale_nonneg hC ρ 0
  | succ i ih =>
    let ψ := sourceGraph α ρ hα hρ i
    let N := ρ^i
    let M := α^2*ρ^(2*i)
    let A : ℝ := 1/((α : ℝ)^2*(ρ : ℝ)^i)
    let β := gridBumpSum ψ N M A
    let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
    have hψd : Differentiable ℝ ψ := ψ.smooth.differentiable (by simp)
    have hψ : LipschitzWith K ψ := graph_lipschitz_of_fderiv_bound ψ hψd K ih
    have hN : 0 < N := pow_pos hρ i
    have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))
    have hA : 0 ≤ A := by dsimp [A];positivity
    have hsize : (K : ℝ)/(N : ℝ) ≤ Real.log 2 := by
      change sourceLipScale C ρ i/((ρ^i : ℕ) : ℝ) ≤ Real.log 2
      rw [Nat.cast_pow,sourceLipScale_div C hρ]
      exact hscale
    have hAN : A*(N : ℝ) = 1/(α : ℝ)^2 := by
      dsimp [A,N]
      push_cast
      field_simp
    have hAM : A*(M : ℝ) = (ρ : ℝ)^i := by
      dsimp [A,M]
      push_cast
      rw [show 2*i = i+i by omega,pow_add]
      field_simp
    have hI : ∀ w, |graphIntrinsicDerivative ψ β w| ≤ C/(α : ℝ)^2 := by
      intro w
      have hh := gridBumpSum_intrinsic_bound ψ hN hM hA hC hβx w
      rw [hAN,abs_of_nonneg (show 0 ≤ 1/(α : ℝ)^2 by positivity)] at hh
      simpa only [β,one_div,mul_comm,div_eq_mul_inv,mul_one] using hh
    have hZ : ∀ w, |graphVerticalDerivative β w| ≤ 2*C*(ρ : ℝ)^i := by
      intro w
      have hh := gridBumpSum_vertical_bound ψ hN hM hA hC hψ hsize hβz w
      rw [hAM,abs_of_nonneg (show 0 ≤ (ρ : ℝ)^i by positivity)] at hh
      convert hh using 1 <;> ring
    have hheight : ∀ w, |ψ w| ≤ 2 := by
      intro w
      have hh := sourceGraph_height α ρ hα hρ hρ2 i w
      have hden : 1 ≤ (α : ℝ)^2 := by nlinarith
      exact hh.trans ((div_le_iff₀ (sq_pos_of_pos ha)).2 (by nlinarith))
    have hpow : 1 ≤ (ρ : ℝ)^i := one_le_pow₀ (by linarith)
    have hb : ∀ w, ‖fderiv ℝ β w‖ ≤ 7*C*(ρ : ℝ)^i := by
      intro w
      have hh := graph_fderiv_norm_bound ψ β w (by norm_num : (0 : ℝ) ≤ 2)
        (by positivity : 0 ≤ C/(α : ℝ)^2) (by positivity : 0 ≤ 2*C*(ρ : ℝ)^i)
        (hheight w) (hI w) (hZ w)
      have hdiv : C/(α : ℝ)^2 ≤ C :=
        (div_le_iff₀ (sq_pos_of_pos ha)).2
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hC)
      have hCp : C ≤ C*(ρ : ℝ)^i := by nlinarith
      nlinarith
    have hprev : sourceLipScale C ρ i ≤ 7*C*(ρ : ℝ)^i := by
      unfold sourceLipScale
      apply (div_le_iff₀ hr).2
      nlinarith [mul_nonneg hC (pow_nonneg hr.le i)]
    have hnext : sourceLipScale C ρ (i+1) = 14*C*(ρ : ℝ)^i := by
      unfold sourceLipScale
      rw [pow_succ]
      field_simp
    have hfun : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) = ψ+β := by
      funext w
      exact sourceGraph_succ α ρ hα hρ i w
    rw [hfun,((hψd q).hasFDerivAt.add
      (((gridBumpSum_contDiff ψ N M A).differentiable (by simp) q).hasFDerivAt)).fderiv]
    calc
      _ ≤ ‖fderiv ℝ ψ q‖+‖fderiv ℝ β q‖ := norm_add_le _ _
      _ ≤ sourceLipScale C ρ i+7*C*(ρ : ℝ)^i := add_le_add (ih q) (hb q)
      _ ≤ sourceLipScale C ρ (i+1) := by rw [hnext];linarith

/-- A valid explicit Lipschitz witness for every actual finite source
graph, independent of α and with the correct scale ratio. -/
theorem sourceGraph_lipschitz (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) :
    LipschitzWith ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
      (sourceGraph α ρ hα hρ i) :=
  graph_lipschitz_of_fderiv_bound _
    ((sourceGraph α ρ hα hρ i).smooth.differentiable (by simp)) _
    (sourceGraph_fderiv_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i)

#print axioms sourceGraph_fderiv_bound
#print axioms sourceGraph_lipschitz

end
end RicciVerification.L1Endpoint
