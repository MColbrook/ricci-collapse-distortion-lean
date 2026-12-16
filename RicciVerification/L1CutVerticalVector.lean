module

public import RicciVerification.L1CutTranslation
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual global finite-truncation vertical perimeter of genuine finite
source cuts. Boolean cut algebra and summable whole-group boundaries
prove symmetric-difference subadditivity and norm stability. All source
ranks and finite truncations are retained. No uniform NY estimate or
corona decomposition is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

lemma finite_ltwo_norm_mono {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι)
    (hu : ∀ i, 0 ≤ u i) (hUV : ∀ i, u i ≤ v i) : ‖u‖ ≤ ‖v‖ := by
  have hSq : ‖u‖^2 ≤ ‖v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Real.norm_eq_abs,sq_abs]
    exact (sq_le_sq₀ (hu i) ((hu i).trans (hUV i))).mpr (hUV i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

section BooleanBoundary
variable {G : Type*} [Group G] [DecidableEq G]

/-- Actual symmetric-difference cuts have subadditive source-oriented
translation perimeter, in every group. -/
theorem rightBoundaryCard_symmDiff_le (A B : Finset G) (g : G) :
    rightBoundaryCard (A∆B) g ≤ rightBoundaryCard A g+rightBoundaryCard B g := by
  have hPoint (x : G) : |cutIndicator (A∆B) (x*g)-cutIndicator (A∆B) x| ≤
      |cutIndicator A (x*g)-cutIndicator A x|+|cutIndicator B (x*g)-cutIndicator B x| := by
    by_cases hxA : x ∈ A <;> by_cases hyA : x*g ∈ A <;>
      by_cases hxB : x ∈ B <;> by_cases hyB : x*g ∈ B <;>
      norm_num [cutIndicator,Finset.mem_symmDiff,hxA,hyA,hxB,hyB]
  have hA := right_cut_distance_summable A g
  have hB := right_cut_distance_summable B g
  have hC := right_cut_distance_summable (A∆B) g
  have hs := Summable.tsum_le_tsum hPoint hC (hA.add hB)
  rw [Summable.tsum_add hA hB] at hs
  simp only [right_cut_distance_eq_boundary] at hs
  exact_mod_cast hs

end BooleanBoundary

open RicciVerification.Lattice

def cutVerticalVector {m : ℕ} (A : Finset (Point m)) (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k => (rightBoundaryCard A (central m ((k.val+1 : ℕ) : ℤ)) : ℝ)/
    ((k.val+1 : ℕ) : ℝ)

lemma cutVerticalVector_nonneg {m : ℕ} (A : Finset (Point m)) (K : ℕ) (k : Fin K) :
    0 ≤ cutVerticalVector A K k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The norm is EXACTLY the actual weighted finite vertical perimeter
expression, with every natural central displacement up to K. -/
theorem cutVerticalVector_norm_sq {m : ℕ} (A : Finset (Point m)) (K : ℕ) :
    ‖cutVerticalVector A K‖^2=∑ k ∈ Finset.Ioc 0 K,
      (rightBoundaryCard A (central m (k : ℤ)) : ℝ)^2/(k : ℝ)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [cutVerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,div_pow]
  let u (k : ℕ) : ℝ := (rightBoundaryCard A (central m (k : ℤ)) : ℝ)^2/(k : ℝ)^2
  change (∑ k : Fin K, u (k.val+1))=∑ k ∈ Finset.Ioc 0 K, u k
  rw [←Finset.sum_range (fun k => u (k+1))]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

/-- Actual source left translations preserve the entire finite vertical
profile, not merely its norm. -/
theorem cutVerticalVector_left_smul {m : ℕ} (A : Finset (Point m)) (a : Point m) (K : ℕ) :
    cutVerticalVector (a • A) K=cutVerticalVector A K := by
  apply PiLp.ext
  intro k
  simp only [cutVerticalVector,PiLp.toLp_apply,rightBoundaryCard_left_smul]

/-- Genuine finite vertical perimeter is subadditive under actual cut
symmetric difference, uniformly in every finite truncation and rank. -/
theorem cutVerticalVector_symmDiff_norm_le {m : ℕ} (A B : Finset (Point m)) (K : ℕ) :
    ‖cutVerticalVector (A∆B) K‖ ≤ ‖cutVerticalVector A K‖+‖cutVerticalVector B K‖ := by
  have hDom : ‖cutVerticalVector (A∆B) K‖ ≤ ‖cutVerticalVector A K+cutVerticalVector B K‖ := by
    apply finite_ltwo_norm_mono _ _ (cutVerticalVector_nonneg (A∆B) K)
    intro k
    simp only [cutVerticalVector,PiLp.toLp_apply,PiLp.add_apply]
    rw [←add_div]
    have hp : (rightBoundaryCard (A∆B) (central m ((k.val+1 : ℕ) : ℤ)) : ℝ) ≤
        (rightBoundaryCard A (central m ((k.val+1 : ℕ) : ℤ)) : ℝ)+
          (rightBoundaryCard B (central m ((k.val+1 : ℕ) : ℤ)) : ℝ) := by
      exact_mod_cast rightBoundaryCard_symmDiff_le A B (central m ((k.val+1 : ℕ) : ℤ))
    exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)
  exact hDom.trans (norm_add_le _ _)

/-- Actual vertical-perimeter norms are stable under genuine finite cut
modifications, with the exact symmetric-difference cut as the error. -/
theorem cutVerticalNorm_modification_le {m : ℕ} (A B : Finset (Point m)) (K : ℕ) :
    |‖cutVerticalVector A K‖-‖cutVerticalVector B K‖| ≤ ‖cutVerticalVector (A∆B) K‖ := by
  have hA := cutVerticalVector_symmDiff_norm_le (A∆B) B K
  have hB := cutVerticalVector_symmDiff_norm_le (A∆B) A K
  have hAA : (A∆B)∆B=A := by simp [symmDiff_assoc]
  have hBB : (A∆B)∆A=B := by rw [symmDiff_comm A B];simp [symmDiff_assoc]
  rw [hAA] at hA
  rw [hBB] at hB
  rw [abs_le]
  constructor <;> linarith

#print axioms rightBoundaryCard_symmDiff_le
#print axioms cutVerticalVector_norm_sq
#print axioms cutVerticalVector_left_smul
#print axioms cutVerticalVector_symmDiff_norm_le
#print axioms cutVerticalNorm_modification_le

end
end RicciVerification.L1Perimeter
