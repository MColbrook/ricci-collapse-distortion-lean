module

public import RicciVerification.L1GridMixedDerivative
public import RicciVerification.L1SourceSecondDerivative
public import RicciVerification.L1SourceIncrementBounds

/-! Actual vertical regularity of each nonlinear source increment.
Every coefficient is a derivative of the constructed graph or insertion;
the stage bound follows from the actual first, second and mixed jets.
It is an ingredient for cross-scale cancellation, not an energy estimate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma intrinsicIncrement_verticalDerivative {ψ β : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : ContDiff ℝ 2 β) (q : ℝ × ℝ) :
    graphVerticalDerivative (intrinsicIncrement ψ β) q =
      graphVerticalDerivative (graphIntrinsicDerivative ψ β) q-
        (β q*graphVerticalDerivative (graphVerticalDerivative (ψ+β)) q+
          graphVerticalDerivative β q*graphVerticalDerivative (ψ+β) q) := by
  have he : intrinsicIncrement ψ β = graphIntrinsicDerivative ψ β-
      β*graphVerticalDerivative (ψ+β) := by
    funext w
    exact graphIntrinsicDerivative_correction (hψ.differentiable (by norm_num) w)
      (hβ.differentiable (by norm_num) w)
  have hI := (graphIntrinsicDerivative_contDiff_one ψ β (hψ.of_le (by norm_num)) hβ).differentiable (by norm_num) q
  have hB := hβ.differentiable (by norm_num) q
  have hZ := (graphVerticalDerivative_contDiff_one (ψ+β) (hψ.add hβ)).differentiable (by norm_num) q
  rw [he]
  change (fderiv ℝ (graphIntrinsicDerivative ψ β-β*graphVerticalDerivative (ψ+β)) q) ((0 : ℝ),1) =
    (fderiv ℝ (graphIntrinsicDerivative ψ β) q) ((0 : ℝ),1)-
      (β q*(fderiv ℝ (graphVerticalDerivative (ψ+β)) q) ((0 : ℝ),1)+
        (fderiv ℝ β q) ((0 : ℝ),1)*graphVerticalDerivative (ψ+β) q)
  have hd := (hI.hasFDerivAt.sub (hB.hasFDerivAt.mul hZ.hasFDerivAt)).fderiv
  have ha := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T ((0 : ℝ),1)) hd
  simpa [Pi.sub_def,Pi.mul_def,mul_comm] using ha

lemma sourceGraph_verticalDerivative_succ_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (sourceGraph α ρ hα hρ (i+1)) q| ≤ 14*C*(ρ : ℝ)^i := by
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hh := (fderiv ℝ (sourceGraph α ρ hα hρ (i+1)) q).le_opNorm (((0 : ℝ),1) : ℝ × ℝ)
  have hv : ‖(((0 : ℝ),1) : ℝ × ℝ)‖ = 1 := by simp
  rw [hv,mul_one,Real.norm_eq_abs] at hh
  have hn := sourceGraph_fderiv_bound C hC hβx hβz α ρ hα hρ hρ2 hscale (i+1) q
  have he : sourceLipScale C ρ (i+1) = 14*C*(ρ : ℝ)^i := by
    unfold sourceLipScale
    rw [pow_succ]
    field_simp
  exact hh.trans (hn.trans_eq he)

/-- The actual increment's vertical derivative has scale rho^(2i), with
one explicit coefficient independent of alpha, stage and grid size. -/
theorem sourceStageIncrement_vertical_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (sourceStageIncrement α ρ hα hρ i) q| ≤
      (10*C+28*C^2)*(ρ : ℝ)^(2*i) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let ψ := sourceGraph α ρ hα hρ i
  let N := ρ^i
  let M := α^2*ρ^(2*i)
  let A : ℝ := 1/((α : ℝ)^2*(ρ : ℝ)^i)
  let β := gridBumpSum ψ N M A
  let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
  have hN : 0 < N := pow_pos hρ i
  have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hsize : (K : ℝ)/(N : ℝ) ≤ Real.log 2 := by
    change sourceLipScale C ρ i/((ρ^i : ℕ) : ℝ) ≤ Real.log 2
    rw [Nat.cast_pow,sourceLipScale_div C hρ]
    exact hscale
  have hAM : A*(M : ℝ) = (ρ : ℝ)^i := by
    dsimp [A,M]
    push_cast
    rw [show 2*i = i+i by omega,pow_add]
    field_simp
  have hB : |β q| ≤ A := gridBumpSum_height ψ hN hM hA q
  have hBz : |graphVerticalDerivative β q| ≤ 2*C*(ρ : ℝ)^i := by
    have hh := gridBumpSum_vertical_bound ψ hN hM hA hC (K := K) hψ hsize hβz q
    rw [hAM,abs_of_nonneg (show 0 ≤ (ρ : ℝ)^i by positivity)] at hh
    nlinarith only [hh]
  have hmix : |graphVerticalDerivative (graphIntrinsicDerivative ψ β) q| ≤ 2*C*(ρ : ℝ)^(2*i) :=
    sourceGrid_mixed_bound C hC hβx hβz hβxz α ρ hα hρ hρ2 hscale i q
  have hfun : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) = ψ+β := by
    funext w
    exact sourceGraph_succ α ρ hα hρ i w
  have hnewz : |graphVerticalDerivative (ψ+β) q| ≤ 14*C*(ρ : ℝ)^i := by
    rw [←hfun]
    exact sourceGraph_verticalDerivative_succ_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q
  have hnewzz : |graphVerticalDerivative (graphVerticalDerivative (ψ+β)) q| ≤
      8*C*(α : ℝ)^2*(ρ : ℝ)^(3*i) := by
    rw [←hfun]
    have hh := sourceGraph_verticalSecondDerivative_bound C hC hβx hβz hβzz α ρ hα hρ hρ2 hscale hρ3 (i+1) q
    have he : sourceSecondScale C α ρ (i+1) = 8*C*(α : ℝ)^2*(ρ : ℝ)^(3*i) := by
      unfold sourceSecondScale
      rw [show 3*(i+1) = 3*i+3 by omega,pow_add]
      field_simp
    exact hh.trans_eq he
  change |graphVerticalDerivative (intrinsicIncrement ψ β) q| ≤ _
  rw [intrinsicIncrement_verticalDerivative (ψ.smooth.of_le (by simp))
    ((gridBumpSum_contDiff ψ N M A).of_le (by simp))]
  calc
    _ ≤ |graphVerticalDerivative (graphIntrinsicDerivative ψ β) q|+
        (|β q| * |graphVerticalDerivative (graphVerticalDerivative (ψ+β)) q|+
          |graphVerticalDerivative β q| * |graphVerticalDerivative (ψ+β) q|) := by
      have hh := norm_sub_le (graphVerticalDerivative (graphIntrinsicDerivative ψ β) q)
        (β q*graphVerticalDerivative (graphVerticalDerivative (ψ+β)) q+
          graphVerticalDerivative β q*graphVerticalDerivative (ψ+β) q)
      have ht := abs_add_le (β q*graphVerticalDerivative (graphVerticalDerivative (ψ+β)) q)
        (graphVerticalDerivative β q*graphVerticalDerivative (ψ+β) q)
      simp only [Real.norm_eq_abs,abs_mul] at hh ht
      linarith
    _ ≤ 2*C*(ρ : ℝ)^(2*i)+
        (A*(8*C*(α : ℝ)^2*(ρ : ℝ)^(3*i))+
          (2*C*(ρ : ℝ)^i)*(14*C*(ρ : ℝ)^i)) :=
      add_le_add hmix (add_le_add (mul_le_mul hB hnewzz (abs_nonneg _) hA)
        (mul_le_mul hBz hnewz (abs_nonneg _) (by positivity)))
    _ = _ := by
      dsimp [A]
      rw [show 3*i = i+2*i by omega,pow_add,show 2*i = i+i by omega,pow_add]
      field_simp [ha.ne',hr.ne'] <;> ring

#print axioms intrinsicIncrement_verticalDerivative
#print axioms sourceGraph_verticalDerivative_succ_bound
#print axioms sourceStageIncrement_vertical_bound

end
end RicciVerification.L1Endpoint
