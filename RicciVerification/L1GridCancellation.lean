module

public import RicciVerification.L1IncrementCancellation
public import RicciVerification.L1GridHeight

/-! Exact cancellation of the actual finite-grid cells in the source
construction. Every smoothness, support, nonnegativity and integrability
hypothesis is discharged from the concrete gridBump, and the domain is
the actual characteristic tile. No prescribed partition or zero-mean
property is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual nonlinear cell increment has zero mean on its genuine tile. -/
theorem gridCellIncrement_integral_zero (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {A : ℝ} (hA : 0 ≤ A) (ij : Fin N × Fin M) :
    (∫ w in characteristicTile ψ ψ.lipschitz
      (cellLeft N ij.1) (1/(N : ℝ)) (cellLeft M ij.2) (1/(M : ℝ)),
        intrinsicIncrement ψ (gridBump ψ N M A ij) w) = 0 :=
  intrinsicIncrement_setIntegral_zero (ψ.smooth.of_le (by simp))
    ((gridBump_contDiff ψ N M A ij).of_le (by simp))
    (gridBump_hasCompactSupport ψ hN hM A ij) (gridBump_nonneg ψ N M hA ij)
    (gridBump_support_tile ψ hN hM A ij)

/-- The actual full finite-grid insertion has zero total increment mean. -/
theorem gridIncrement_integral_zero (ψ : CompactGraph) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (A : ℝ) :
    (∫ w : ℝ × ℝ, intrinsicIncrement ψ (gridBumpSum ψ N M A) w) = 0 :=
  intrinsicIncrement_integral_zero (ψ.smooth.of_le (by simp))
    ((gridBumpSum_contDiff ψ N M A).of_le (by simp))
    (gridBumpSum_hasCompactSupport ψ hN hM A)

/-- Exact zero mean for each actual source-stage intrinsic-derivative
increment, at every finite stage and every positive integer alpha,rho. -/
theorem sourceGraph_intrinsicIncrement_integral_zero (α ρ : ℕ)
    (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) :
    (∫ w : ℝ × ℝ,
      graphIntrinsicDerivative (sourceGraph α ρ hα hρ (i+1)) (sourceGraph α ρ hα hρ (i+1)) w-
        graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) w) = 0 := by
  have he : (sourceGraph α ρ hα hρ (i+1) : ℝ × ℝ → ℝ) =
      (sourceGraph α ρ hα hρ i : ℝ × ℝ → ℝ)+
        gridBumpSum (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
          (1/((α : ℝ)^2*(ρ : ℝ)^i)) := by
    funext w
    exact sourceGraph_succ α ρ hα hρ i w
  rw [he]
  exact gridIncrement_integral_zero (sourceGraph α ρ hα hρ i) (pow_pos hρ i)
    (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) _

#print axioms gridCellIncrement_integral_zero
#print axioms gridIncrement_integral_zero
#print axioms sourceGraph_intrinsicIncrement_integral_zero

end
end RicciVerification.L1Endpoint
