module

public import RicciVerification.L1IncrementIntrinsic
public import RicciVerification.L1SourceIntrinsicSum
public import RicciVerification.L1GridIntrinsicSecond

/-! Genuine adapted regularity of the actual source stage increments.
All jets of the actual input graph and inserted grid are discharged by
the checked source inductions and the actual commutator. No adapted
increment bound, cancellation pairing or uniform energy is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceGraph_verticalDerivative_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    |graphVerticalDerivative (sourceGraph α ρ hα hρ i) q| ≤ 14*C*(ρ : ℝ)^i := by
  have hr1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  have hh := (fderiv ℝ (sourceGraph α ρ hα hρ i) q).le_opNorm (((0 : ℝ),1) : ℝ × ℝ)
  have hv : ‖(((0 : ℝ),1) : ℝ × ℝ)‖ = 1 := by simp
  rw [hv,mul_one,Real.norm_eq_abs] at hh
  have hn := sourceGraph_fderiv_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q
  have he : sourceLipScale C ρ i ≤ 14*C*(ρ : ℝ)^i := by
    unfold sourceLipScale
    exact div_le_self (by positivity) hr1
  exact hh.trans (hn.trans he)

/-- Actual adapted derivative of the new source graph's vertical
partial, measured in the old source field. -/
theorem sourceGrid_newVertical_intrinsic_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    (i : ℕ) (q : ℝ × ℝ) :
    |graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (graphVerticalDerivative (sourceGraph α ρ hα hρ (i+1))) q| ≤
        (22*C+252*C^2)*(ρ : ℝ)^(2*i) := by
  have hr1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  let ψ := sourceGraph α ρ hα hρ i
  let β := gridBumpSum ψ (ρ^i) (α^2*ρ^(2*i)) (1/((α : ℝ)^2*(ρ : ℝ)^i))
  have hfun : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) = ψ+β := by
    funext w
    exact sourceGraph_succ α ρ hα hρ i w
  have hI : |graphVerticalDerivative (graphIntrinsicDerivative ψ ψ) q| ≤
      2*(10*C+28*C^2)*(ρ : ℝ)^(2*i) := by
    have hh := sourceGraph_verticalIntrinsicDerivative_bound C hC hβx hβz hβzz hβxz
      α ρ hα hρ hρ2 hscale hρ3 i q
    exact hh.trans (div_le_self (by positivity) (one_le_pow₀ hr1))
  have hmix : |graphVerticalDerivative (graphIntrinsicDerivative ψ β) q| ≤ 2*C*(ρ : ℝ)^(2*i) :=
    sourceGrid_mixed_bound C hC hβx hβz hβxz α ρ hα hρ hρ2 hscale i q
  have hold : |graphVerticalDerivative ψ q| ≤ 14*C*(ρ : ℝ)^i :=
    sourceGraph_verticalDerivative_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q
  have hnew : |graphVerticalDerivative (ψ+β) q| ≤ 14*C*(ρ : ℝ)^i := by
    rw [←hfun]
    exact sourceGraph_verticalDerivative_succ_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q
  rw [hfun,graphIntrinsicDerivative_newVertical (ψ.smooth.of_le (by simp))
    ((gridBumpSum_contDiff ψ _ _ _).of_le (by simp))]
  calc
    _ ≤ |graphVerticalDerivative (graphIntrinsicDerivative ψ ψ) q|+
        |graphVerticalDerivative (graphIntrinsicDerivative ψ β) q|+
        |graphVerticalDerivative ψ q| * |graphVerticalDerivative (ψ+β) q| := by
      have hh := abs_add_le
        (graphVerticalDerivative (graphIntrinsicDerivative ψ ψ) q+
          graphVerticalDerivative (graphIntrinsicDerivative ψ β) q)
        (graphVerticalDerivative ψ q*graphVerticalDerivative (ψ+β) q)
      have ht := abs_add_le (graphVerticalDerivative (graphIntrinsicDerivative ψ ψ) q)
        (graphVerticalDerivative (graphIntrinsicDerivative ψ β) q)
      rw [abs_mul] at hh
      linarith
    _ ≤ 2*(10*C+28*C^2)*(ρ : ℝ)^(2*i)+2*C*(ρ : ℝ)^(2*i)+
        (14*C*(ρ : ℝ)^i)*(14*C*(ρ : ℝ)^i) :=
      add_le_add (add_le_add hI hmix) (mul_le_mul hold hnew (abs_nonneg _) (by positivity))
    _ = _ := by rw [show 2*i = i+i by omega,pow_add];ring

/-- Actual scale alpha^-2 rho^i for the adapted derivative of each
nonlinear increment, with an explicit absolute bump-dependent constant. -/
theorem sourceStageIncrement_intrinsic_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    (i : ℕ) (q : ℝ × ℝ) :
    |graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceStageIncrement α ρ hα hρ i) q| ≤
      (23*C+266*C^2)*(ρ : ℝ)^i/(α : ℝ)^2 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let ψ := sourceGraph α ρ hα hρ i
  let N := ρ^i
  let M := α^2*ρ^(2*i)
  let A : ℝ := 1/((α : ℝ)^2*(ρ : ℝ)^i)
  let β := gridBumpSum ψ N M A
  have hN : 0 < N := pow_pos hρ i
  have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hAN : A*(N : ℝ) = 1/(α : ℝ)^2 := by
    dsimp [A,N]
    push_cast
    field_simp
  have hI : |graphIntrinsicDerivative ψ β q| ≤ C/(α : ℝ)^2 := by
    have hh := gridBumpSum_intrinsic_bound ψ hN hM hA hC hβx q
    rw [hAN,abs_of_nonneg (show 0 ≤ 1/(α : ℝ)^2 by positivity)] at hh
    exact hh.trans_eq (by ring)
  have hII : |graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ β) q| ≤ C*(ρ : ℝ)^i/(α : ℝ)^2 :=
    sourceGrid_intrinsicSecond_bound C hC hβxx α ρ hα hρ i q
  have hheight : |β q| ≤ A := gridBumpSum_height ψ hN hM hA q
  have hfun : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) = ψ+β := by
    funext w
    exact sourceGraph_succ α ρ hα hρ i w
  have hnewz : |graphVerticalDerivative (ψ+β) q| ≤ 14*C*(ρ : ℝ)^i := by
    rw [←hfun]
    exact sourceGraph_verticalDerivative_succ_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q
  have hnewIz : |graphIntrinsicDerivative ψ (graphVerticalDerivative (ψ+β)) q| ≤
      (22*C+252*C^2)*(ρ : ℝ)^(2*i) := by
    rw [←hfun]
    exact sourceGrid_newVertical_intrinsic_bound C hC hβx hβz hβzz hβxz
      α ρ hα hρ hρ2 hscale hρ3 i q
  change |graphIntrinsicDerivative ψ (intrinsicIncrement ψ β) q| ≤ _
  rw [intrinsicIncrement_intrinsicDerivative (ψ.smooth.of_le (by simp))
    ((gridBumpSum_contDiff ψ N M A).of_le (by simp))]
  calc
    _ ≤ |graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ β) q|+
        (|β q| * |graphIntrinsicDerivative ψ (graphVerticalDerivative (ψ+β)) q|+
          |graphIntrinsicDerivative ψ β q| * |graphVerticalDerivative (ψ+β) q|) := by
      have hh := norm_sub_le (graphIntrinsicDerivative ψ (graphIntrinsicDerivative ψ β) q)
        (β q*graphIntrinsicDerivative ψ (graphVerticalDerivative (ψ+β)) q+
          graphIntrinsicDerivative ψ β q*graphVerticalDerivative (ψ+β) q)
      have ht := abs_add_le (β q*graphIntrinsicDerivative ψ (graphVerticalDerivative (ψ+β)) q)
        (graphIntrinsicDerivative ψ β q*graphVerticalDerivative (ψ+β) q)
      simp only [Real.norm_eq_abs,abs_mul] at hh ht
      linarith
    _ ≤ C*(ρ : ℝ)^i/(α : ℝ)^2+
        (A*((22*C+252*C^2)*(ρ : ℝ)^(2*i))+
          (C/(α : ℝ)^2)*(14*C*(ρ : ℝ)^i)) :=
      add_le_add hII (add_le_add (mul_le_mul hheight hnewIz (abs_nonneg _) hA)
        (mul_le_mul hI hnewz (abs_nonneg _) (by positivity)))
    _ = _ := by
      dsimp [A]
      rw [show 2*i = i+i by omega,pow_add]
      field_simp [ha.ne',hr.ne'] <;> ring

#print axioms sourceGraph_verticalDerivative_bound
#print axioms sourceGrid_newVertical_intrinsic_bound
#print axioms sourceStageIncrement_intrinsic_bound

end
end RicciVerification.L1Endpoint
