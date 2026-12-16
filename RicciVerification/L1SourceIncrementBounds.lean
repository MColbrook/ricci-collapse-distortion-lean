module

public import RicciVerification.L1SourceDerivative
public import RicciVerification.L1GridCancellation

/-! Actual pointwise size and support of each source intrinsic-derivative
increment. The O(alpha^-2) bound follows from the actual source first
partials, concrete bump height and the exact nonlinear correction. It is
a diagonal-energy ingredient, not an almost-orthogonality conclusion. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

def sourceStageIncrement (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) : ℝ × ℝ → ℝ :=
  intrinsicIncrement (sourceGraph α ρ hα hρ i)
    (gridBumpSum (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
      (1/((α : ℝ)^2*(ρ : ℝ)^i)))

lemma sourceStageIncrement_eq (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) (q : ℝ × ℝ) :
    sourceStageIncrement α ρ hα hρ i q =
      graphIntrinsicDerivative (sourceGraph α ρ hα hρ (i+1)) (sourceGraph α ρ hα hρ (i+1)) q-
        graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) q := by
  have he : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) =
      (sourceGraph α ρ hα hρ i : ℝ × ℝ → ℝ)+
        gridBumpSum (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
          (1/((α : ℝ)^2*(ρ : ℝ)^i)) := by
    funext w
    exact sourceGraph_succ α ρ hα hρ i w
  rw [he]
  rfl

lemma sourceStageIncrement_support_unit (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) :
    Function.support (sourceStageIncrement α ρ hα hρ i) ⊆
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  apply (intrinsicIncrement_support ((sourceGraph α ρ hα hρ i).smooth.of_le (by simp))
    ((gridBumpSum_contDiff _ _ _ _).of_le (by simp))
    (gridBumpSum_nonneg _ _ _ (by positivity))).trans
  exact gridBumpSum_support_unit _ (pow_pos hρ i)
    (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) _

/-- Genuine O(alpha^-2) size of every actual finite source increment;
there is no stage count or grid-cardinality factor. -/
theorem sourceStageIncrement_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    |sourceStageIncrement α ρ hα hρ i q| ≤ 15*C/(α : ℝ)^2 := by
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
    simpa only [β,one_div,mul_comm,div_eq_mul_inv,mul_one] using hh
  have hheight : |β q| ≤ A := gridBumpSum_height ψ hN hM hA q
  have hfun : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) = ψ+β := by
    funext w
    exact sourceGraph_succ α ρ hα hρ i w
  have hnew : |graphVerticalDerivative (ψ+β) q| ≤ 14*C*(ρ : ℝ)^i := by
    rw [← hfun]
    have hh := (fderiv ℝ (sourceGraph α ρ hα hρ (i+1)) q).le_opNorm (((0 : ℝ),1) : ℝ × ℝ)
    have hv : ‖(((0 : ℝ),1) : ℝ × ℝ)‖ = 1 := by simp
    rw [hv,mul_one,Real.norm_eq_abs] at hh
    have hn := sourceGraph_fderiv_bound C hC hβx hβz α ρ hα hρ hρ2 hscale (i+1) q
    have he : sourceLipScale C ρ (i+1) = 14*C*(ρ : ℝ)^i := by
      unfold sourceLipScale
      rw [pow_succ]
      field_simp
    exact hh.trans (hn.trans_eq he)
  have hprod : A*(14*C*(ρ : ℝ)^i) = 14*C/(α : ℝ)^2 := by
    dsimp [A]
    field_simp
  change |intrinsicIncrement ψ β q| ≤ _
  unfold intrinsicIncrement
  rw [graphIntrinsicDerivative_correction (ψ.smooth.differentiable (by simp) q)
    ((gridBumpSum_contDiff ψ N M A).differentiable (by simp) q)]
  calc
    _ ≤ |graphIntrinsicDerivative ψ β q|+|β q*graphVerticalDerivative (ψ+β) q| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (graphIntrinsicDerivative ψ β q) (β q*graphVerticalDerivative (ψ+β) q)
    _ = |graphIntrinsicDerivative ψ β q|+|β q| * |graphVerticalDerivative (ψ+β) q| := by rw [abs_mul]
    _ ≤ C/(α : ℝ)^2+A*(14*C*(ρ : ℝ)^i) :=
      add_le_add hI (mul_le_mul hheight hnew (abs_nonneg _) hA)
    _ = 15*C/(α : ℝ)^2 := by rw [hprod];ring

#print axioms sourceStageIncrement_eq
#print axioms sourceStageIncrement_support_unit
#print axioms sourceStageIncrement_bound

end
end RicciVerification.L1Endpoint
