module

public import RicciVerification.L1GridSecondDerivative
public import RicciVerification.L1SourceDerivative

/-! Actual second vertical partials of every finite source graph. The
induction uses the proved nonlinear characteristic-bump second variation,
actual tile separation and the already established genuine Lipschitz
witness. A single absolute rho closes the true derivative recurrence;
no second-partial bound is stored in the graph construction record. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graphVerticalDerivative_zero : graphVerticalDerivative (fun _ : ℝ × ℝ => (0 : ℝ)) =
    fun _ => 0 := by
  funext q
  unfold graphVerticalDerivative
  rw [fderiv_const_apply]
  rfl

lemma graphVerticalDerivative_add_fun {f g : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    graphVerticalDerivative (f+g) = graphVerticalDerivative f+graphVerticalDerivative g := by
  funext q
  unfold graphVerticalDerivative
  rw [((hf q).hasFDerivAt.add (hg q).hasFDerivAt).fderiv]
  rfl

lemma graphVerticalDerivative_second_add {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    graphVerticalDerivative (graphVerticalDerivative (f+g)) =
      graphVerticalDerivative (graphVerticalDerivative f)+graphVerticalDerivative (graphVerticalDerivative g) := by
  rw [graphVerticalDerivative_add_fun (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    graphVerticalDerivative_add_fun
      ((graphVerticalDerivative_contDiff_one f hf).differentiable (by norm_num))
      ((graphVerticalDerivative_contDiff_one g hg).differentiable (by norm_num))]

/-- The expected actual source scale alpha²rho^(3i), with the previous
stage's rho^-3 gain retained. -/
def sourceSecondScale (C : ℝ) (α ρ i : ℕ) : ℝ :=
  8*C*(α : ℝ)^2*(ρ : ℝ)^(3*i)/(ρ : ℝ)^3

lemma sourceSecondScale_nonneg {C : ℝ} (hC : 0 ≤ C) (α ρ i : ℕ) :
    0 ≤ sourceSecondScale C α ρ i := by unfold sourceSecondScale;positivity

lemma sourceSecondScale_step {C : ℝ} (hC : 0 ≤ C) (α ρ : ℕ) (hρ : 0 < ρ)
    (hρ3 : 2+8*C ≤ (ρ : ℝ)^3) (i : ℕ) :
    sourceSecondScale C α ρ i+4*(ρ : ℝ)^i*C*
      (sourceSecondScale C α ρ i/(ρ : ℝ)^i+(α : ℝ)^2*(ρ : ℝ)^(2*i)) ≤
      sourceSecondScale C α ρ (i+1) := by
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hcoef : (1+4*C)*8*C/(ρ : ℝ)^3+4*C ≤ 8*C := by
    have hh := mul_le_mul_of_nonneg_right hρ3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
    have hb : (1+4*C)*8*C/(ρ : ℝ)^3 ≤ 4*C :=
      (div_le_iff₀ (pow_pos hr 3)).2 (by nlinarith only [hh])
    linarith
  have he : sourceSecondScale C α ρ i+4*(ρ : ℝ)^i*C*
      (sourceSecondScale C α ρ i/(ρ : ℝ)^i+(α : ℝ)^2*(ρ : ℝ)^(2*i)) =
      ((α : ℝ)^2*(ρ : ℝ)^(3*i))*((1+4*C)*8*C/(ρ : ℝ)^3+4*C) := by
    unfold sourceSecondScale
    rw [show 2*i = i+i by omega,show 3*i = i+i+i by omega,pow_add,pow_add]
    field_simp [hr.ne']
    ring
  have hn : sourceSecondScale C α ρ (i+1) = ((α : ℝ)^2*(ρ : ℝ)^(3*i))*(8*C) := by
    unfold sourceSecondScale
    rw [show 3*(i+1) = 3*i+3 by omega,pow_add]
    field_simp [hr.ne']
  rw [he,hn]
  exact mul_le_mul_of_nonneg_left hcoef (by positivity)

/-- Genuine actual second-vertical-partial induction, all finite i and
alpha≥1, with one feasible absolute rho depending only on the fixed bump. -/
theorem sourceGraph_verticalSecondDerivative_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (graphVerticalDerivative (sourceGraph α ρ hα hρ i)) q| ≤
      sourceSecondScale C α ρ i := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  induction i generalizing q with
  | zero =>
    change |graphVerticalDerivative (graphVerticalDerivative (fun _ : ℝ × ℝ => (0 : ℝ))) q| ≤ _
    rw [graphVerticalDerivative_zero,graphVerticalDerivative_zero]
    simpa only [abs_zero] using sourceSecondScale_nonneg hC α ρ 0
  | succ i ih =>
    let ψ := sourceGraph α ρ hα hρ i
    let N := ρ^i
    let M := α^2*ρ^(2*i)
    let A : ℝ := 1/((α : ℝ)^2*(ρ : ℝ)^i)
    let β := gridBumpSum ψ N M A
    let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
    have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale i
    have hN : 0 < N := pow_pos hρ i
    have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))
    have hsize : (K : ℝ)/(N : ℝ) ≤ Real.log 2 := by
      change sourceLipScale C ρ i/((ρ^i : ℕ) : ℝ) ≤ Real.log 2
      rw [Nat.cast_pow,sourceLipScale_div C hρ]
      exact hscale
    have hAM : A*(M : ℝ) = (ρ : ℝ)^i := by
      dsimp [A,M]
      push_cast
      rw [show 2*i = i+i by omega,pow_add]
      field_simp
    have hb : |graphVerticalDerivative (graphVerticalDerivative β) q| ≤
        4*(ρ : ℝ)^i*C*(sourceSecondScale C α ρ i/(ρ : ℝ)^i+
          (α : ℝ)^2*(ρ : ℝ)^(2*i)) := by
      have hh := gridBumpSum_second_bound ψ hN hM A (sourceSecondScale_nonneg hC α ρ i) hC
        (K := K) hψ hsize ih hβz hβzz q
      rw [hAM,abs_of_nonneg (show 0 ≤ (ρ : ℝ)^i by positivity)] at hh
      simpa only [β,N,M,Nat.cast_pow,Nat.cast_mul] using hh
    have hfun : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) = ψ+β := by
      funext w
      exact sourceGraph_succ α ρ hα hρ i w
    rw [hfun,graphVerticalDerivative_second_add (ψ.smooth.of_le (by simp))
      ((gridBumpSum_contDiff ψ N M A).of_le (by simp))]
    change |graphVerticalDerivative (graphVerticalDerivative ψ) q+
      graphVerticalDerivative (graphVerticalDerivative β) q| ≤ _
    exact ((abs_add_le _ _).trans (add_le_add (ih q) hb)).trans
      (sourceSecondScale_step hC α ρ hρ hρ3 i)

#print axioms sourceSecondScale_step
#print axioms sourceGraph_verticalSecondDerivative_bound

end
end RicciVerification.L1Endpoint
