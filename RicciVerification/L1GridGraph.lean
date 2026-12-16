module

public import RicciVerification.L1CompactGraph
public import RicciVerification.L1Bump
public import RicciVerification.L1CharacteristicTiles

/-! Actual finite characteristic-grid graph construction for the
Naor--Young constructive m=1,L1 endpoint. Every inserted bump is the
already defined genuine inverse-flow bump. All finite iterates are
proved smooth, globally compactly supported, nonnegative, and zero
outside the open unit square. No energy, almost-orthogonality or oscillation conclusion
is stored among these input data or assumed here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

def cellLeft (N : ℕ) (i : Fin N) : ℝ := (i.val : ℝ)/(N : ℝ)

lemma cellLeft_nonneg {N : ℕ} (hN : 0 < N) (i : Fin N) : 0 ≤ cellLeft N i := by
  unfold cellLeft
  positivity

lemma cellRight_le_one {N : ℕ} (hN : 0 < N) (i : Fin N) :
    cellLeft N i+1/(N : ℝ) ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cellLeft,← add_div]
  apply (div_le_one hNr).2
  exact_mod_cast Nat.succ_le_of_lt i.isLt

lemma cellRight_le_next {N : ℕ} (hN : 0 < N) {i j : Fin N} (hij : i < j) :
    cellLeft N i+1/(N : ℝ) ≤ cellLeft N j := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cellLeft,cellLeft,← add_div]
  apply (div_le_div_iff_of_pos_right hNr).2
  exact_mod_cast Nat.succ_le_of_lt hij

/-- The actual source bump on one characteristic grid cell. -/
def gridBump (ψ : CompactGraph) (N M : ℕ) (A : ℝ) (ij : Fin N × Fin M) : ℝ × ℝ → ℝ :=
  characteristicBump ψ ψ.lipschitz (cellLeft N ij.1,cellLeft M ij.2)
    A (1/(N : ℝ)) (1/(M : ℝ)) baseBumpFunction

lemma gridBump_contDiff (ψ : CompactGraph) (N M : ℕ) (A : ℝ) (ij : Fin N × Fin M) :
    ContDiff ℝ ∞ (gridBump ψ N M A ij) := by
  apply characteristicBump_contDiff (n := ⊤)
  · simpa using ψ.smooth
  · simpa using baseBumpFunction_contDiff

lemma gridBump_hasCompactSupport (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) : HasCompactSupport (gridBump ψ N M A ij) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  exact characteristicBump_hasCompactSupport ψ ψ.lipschitz
    (cellLeft N ij.1,cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ))
    (by positivity) (by positivity) baseBumpFunction_hasCompactSupport

lemma gridBump_nonneg (ψ : CompactGraph) (N M : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (ij : Fin N × Fin M) (w : ℝ × ℝ) : 0 ≤ gridBump ψ N M A ij w :=
  mul_nonneg hA (baseBumpFunction_mem _).1

/-- All actual bump supports stay inside the true unit-square graph
patch, including the first/last rows and columns. -/
theorem gridBump_support_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) (ij : Fin N × Fin M) :
    Function.support (gridBump ψ N M A ij) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs := characteristicBump_support_tile ψ ψ.lipschitz
    (cellLeft N ij.1) (cellLeft M ij.2) A (1/(N : ℝ)) (1/(M : ℝ))
    (by positivity) (by positivity) baseBumpFunction_support
  intro w hw
  obtain ⟨st,hst,hround⟩ := hs hw
  have hvertical : st.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (cellLeft_nonneg hM ij.2) hst.2.1,
      lt_of_lt_of_le hst.2.2 (cellRight_le_one hM ij.2)⟩
  rw [← hround]
  constructor
  · rw [intrinsicChart_fst]
    exact ⟨by linarith [cellLeft_nonneg hN ij.1,hst.1.1],
      by linarith [cellRight_le_one hN ij.1,hst.1.2]⟩
  · simpa only [intrinsicChart,zero_add] using intrinsicFlow_preserves_strip ψ ψ.lipschitz
      ψ.boundary_zero ψ.boundary_one (cellLeft N ij.1) st.2 st.1 hvertical

/-- A genuine finite sum, not a prescribed graph-energy witness. -/
def gridBumpSum (ψ : CompactGraph) (N M : ℕ) (A : ℝ) (w : ℝ × ℝ) : ℝ :=
  ∑ ij : Fin N × Fin M, gridBump ψ N M A ij w

lemma gridBumpSum_contDiff (ψ : CompactGraph) (N M : ℕ) (A : ℝ) :
    ContDiff ℝ ∞ (gridBumpSum ψ N M A) :=
  ContDiff.sum (fun ij _ => gridBump_contDiff ψ N M A ij)

lemma gridBumpSum_hasCompactSupport (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : ℝ) : HasCompactSupport (gridBumpSum ψ N M A) := by
  have hf : (∑ ij : Fin N × Fin M, gridBump ψ N M A ij) = gridBumpSum ψ N M A := by
    funext w
    simp only [Finset.sum_apply,gridBumpSum]
  rw [← hf]
  exact HasCompactSupport.finset_sum (fun ij _ => gridBump_hasCompactSupport ψ hN hM A ij)

lemma gridBumpSum_nonneg (ψ : CompactGraph) (N M : ℕ) {A : ℝ} (hA : 0 ≤ A) (w : ℝ × ℝ) :
    0 ≤ gridBumpSum ψ N M A w :=
  Finset.sum_nonneg (fun ij _ => gridBump_nonneg ψ N M hA ij w)

lemma gridBumpSum_support_unit (ψ : CompactGraph) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (A : ℝ) :
    Function.support (gridBumpSum ψ N M A) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro w hw
  by_contra hh
  have hz (ij : Fin N × Fin M) : gridBump ψ N M A ij w = 0 := by
    by_contra hn
    exact hh (gridBump_support_unit ψ hN hM A ij hn)
  exact hw (by simp only [gridBumpSum,hz,Finset.sum_const_zero])

/-- One complete actual finite-grid insertion, with all regularity and
support properties proved from the displayed concrete formula. -/
def gridGraph (ψ : CompactGraph) (N M : ℕ) (A : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hA : 0 ≤ A) : CompactGraph where
  toFun := gridBumpSum ψ N M A
  smooth := gridBumpSum_contDiff ψ N M A
  compact := gridBumpSum_hasCompactSupport ψ hN hM A
  support_unit := gridBumpSum_support_unit ψ hN hM A
  nonnegative := gridBumpSum_nonneg ψ N M hA

/-- Actual source iteration for integer α>=1 and any integer ρ>=1:
N_i=ρ^i, M_i=α²ρ^(2i), A_i=α^(-2)ρ^(-i). Later quantitative arguments
will fix a sufficiently large absolute ρ and use i<=α⁴. -/
def sourceGraph (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) : ℕ → CompactGraph
  | 0 => CompactGraph.zero
  | i+1 => CompactGraph.add (sourceGraph α ρ hα hρ i)
      (gridGraph (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
        (1/((α : ℝ)^2*(ρ : ℝ)^i))
        (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) (by
          have ha : (0 : ℝ) < α := by exact_mod_cast hα
          have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
          positivity))

@[simp] theorem sourceGraph_zero (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (q : ℝ × ℝ) :
    sourceGraph α ρ hα hρ 0 q = 0 := rfl

theorem sourceGraph_succ (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) (q : ℝ × ℝ) :
    sourceGraph α ρ hα hρ (i+1) q = sourceGraph α ρ hα hρ i q+
      gridBumpSum (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i))
        (1/((α : ℝ)^2*(ρ : ℝ)^i)) q := rfl

#print axioms gridBump_support_unit
#print axioms gridGraph
#print axioms sourceGraph
#print axioms sourceGraph_succ

end
end RicciVerification.L1Endpoint
