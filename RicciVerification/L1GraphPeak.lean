module

public import RicciVerification.L1GridHeight
import Mathlib.Tactic.FieldSimp

/-! Nonvacuity of the actual finite graph construction: a real cell
centre realizes the inserted amplitude, the finite sum has an actual
peak, and every positive source stage is nonzero. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma gridBump_at_centre (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) :
    gridBump ψ N M A ij (intrinsicChart ψ ψ.lipschitz
      (cellLeft N ij.1,cellLeft M ij.2) ((1/(N : ℝ))/2,(1/(M : ℝ))/2)) = A := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  change characteristicBump ψ ψ.lipschitz (cellLeft N ij.1,cellLeft M ij.2)
    A (1/(N : ℝ)) (1/(M : ℝ)) baseBumpFunction _ = A
  rw [characteristicBump_apply_chart]
  have hs (u : ℝ) (hu : u ≠ 0) : (u/2)/u = (1 : ℝ)/2 := by field_simp
  rw [hs (1/(N : ℝ)) (by positivity),hs (1/(M : ℝ)) (by positivity),
    baseBumpFunction_centre,mul_one]

/-- The actual grid sum attains exactly its amplitude at a genuine cell
centre, so the construction cannot hide a constant-zero graph. -/
theorem gridBumpSum_exists_peak (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {A : ℝ} (hA : 0 ≤ A) : ∃ w : ℝ × ℝ, gridBumpSum ψ N M A w = A := by
  let ij : Fin N × Fin M := (⟨0,hN⟩,⟨0,hM⟩)
  let w := intrinsicChart ψ ψ.lipschitz (cellLeft N ij.1,cellLeft M ij.2)
    ((1/(N : ℝ))/2,(1/(M : ℝ))/2)
  have hlo : A ≤ gridBumpSum ψ N M A w := by
    calc
      A = gridBump ψ N M A ij w := (gridBump_at_centre ψ hN hM A ij).symm
      _ ≤ ∑ j : Fin N × Fin M, gridBump ψ N M A j w :=
        Finset.single_le_sum (fun j _ => gridBump_nonneg ψ N M hA j w) (Finset.mem_univ ij)
  have hhi : gridBumpSum ψ N M A w ≤ A :=
    (le_abs_self _).trans (gridBumpSum_height ψ hN hM hA w)
  exact ⟨w,le_antisymm hhi hlo⟩

/-- The first actual source stage has a peak of height α^(-2). -/
theorem sourceGraph_first_peak (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ q : ℝ × ℝ, sourceGraph α ρ hα hρ 1 q = 1/(α : ℝ)^2 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨q,hq⟩ := gridBumpSum_exists_peak (sourceGraph α ρ hα hρ 0)
    (pow_pos hρ 0) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*0)))
    (show (0 : ℝ) ≤ 1/((α : ℝ)^2*(ρ : ℝ)^0) by positivity)
  refine ⟨q,?_⟩
  rw [show (1 : ℕ) = 0+1 from rfl,sourceGraph_succ,sourceGraph_zero,zero_add]
  simpa only [pow_zero,mul_one] using hq

/-- Every positive finite source stage is nonzero, proved from the
actual peak and actual nonnegative insertions. -/
theorem sourceGraph_succ_nonzero (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) :
    ∃ q : ℝ × ℝ, 0 < sourceGraph α ρ hα hρ (i+1) q := by
  induction i with
  | zero =>
    obtain ⟨q,hq⟩ := sourceGraph_first_peak α ρ hα hρ
    refine ⟨q,?_⟩
    rw [hq]
    have ha : (0 : ℝ) < α := by exact_mod_cast hα
    positivity
  | succ i hi =>
    obtain ⟨q,hq⟩ := hi
    refine ⟨q,?_⟩
    rw [sourceGraph_succ]
    exact add_pos_of_pos_of_nonneg hq (gridBumpSum_nonneg _ _ _ (by positivity) q)

#print axioms gridBumpSum_exists_peak
#print axioms sourceGraph_first_peak
#print axioms sourceGraph_succ_nonzero

end
end RicciVerification.L1Endpoint
