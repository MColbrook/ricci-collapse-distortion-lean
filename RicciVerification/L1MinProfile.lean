module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine finite weighted min-profile bound. The inverse-square tail
reuses Mathlib's kernel-checked sum_Ioo_inv_sq_le (Apache-2.0) at the
pinned version, as in the earlier Hilbert frequency proof. Every
truncation and the zero-height case are included. No native numerical
execution or assumed asymptotic estimate supports the result. -/
@[expose] public section
set_option maxHeartbeats 1300000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

def minProfileTerm (N k : ℕ) : ℝ := ((min k N : ℕ) : ℝ)^2/(k : ℝ)^2

lemma minProfileTerm_nonneg (N k : ℕ) : 0 ≤ minProfileTerm N k := by
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma minProfileTerm_le_one (N k : ℕ) : minProfileTerm N k ≤ 1 := by
  by_cases hk : k=0
  · simp [minProfileTerm,hk]
  · have hkPos : (0 : ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply (div_le_iff₀ (sq_pos_of_pos hkPos)).mpr
    have hmin : (((min k N : ℕ) : ℝ)) ≤ k := by exact_mod_cast Nat.min_le_left k N
    have hm0 : (0 : ℝ) ≤ ((min k N : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hm0]

/-- The actual weighted min(t,N) profile has uniformly bounded sum at
EVERY finite truncation, including N=0 and K=0. -/
theorem min_profile_weight_partial_bound (N K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 K, minProfileTerm N k) ≤ 3*(N : ℝ) := by
  let M := N+K
  have hFirst : (∑ k ∈ Ioc 0 N, minProfileTerm N k) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 N, (1 : ℝ) := Finset.sum_le_sum fun k _ => minProfileTerm_le_one N k
      _ = _ := by simp
  have hTailSet : Ioc N M=Ioo N (M+1) := by ext k;simp only [mem_Ioc,mem_Ioo];omega
  have hTail : (∑ k ∈ Ioc N M, minProfileTerm N k) ≤ 2*(N : ℝ) := by
    have hRecip : (∑ k ∈ Ioc N M, minProfileTerm N k) ≤
        (N : ℝ)^2*(2/((N : ℝ)+1)) := by
      calc
        _ = (N : ℝ)^2*∑ k ∈ Ioo N (M+1), ((k : ℝ)^2)⁻¹ := by
          rw [hTailSet,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hNk : N ≤ k := Nat.le_of_lt (Finset.mem_Ioo.mp hk).1
          simp only [minProfileTerm,Nat.min_eq_right hNk,div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (M+1)) (sq_nonneg _)
    have hDen : (0 : ℝ)<(N : ℝ)+1 := by positivity
    have hLast : (N : ℝ)^2*(2/((N : ℝ)+1)) ≤ 2*(N : ℝ) := by
      have he : (N : ℝ)^2*(2/((N : ℝ)+1))=((N : ℝ)^2*2)/((N : ℝ)+1) := by ring
      rw [he]
      apply (div_le_iff₀ hDen).mpr
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      nlinarith [hN0]
    exact hRecip.trans hLast
  have hDis : Disjoint (Ioc 0 N) (Ioc N M) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have h1 := (Finset.mem_Ioc.mp hk).2
    have h2 := (Finset.mem_Ioc.mp hk').1
    omega
  have hUnion : Ioc 0 M=Ioc 0 N∪Ioc N M := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_union]
    have hNM : N ≤ M := by dsimp [M];omega
    omega
  have hSub : Ioc 0 K ⊆ Ioc 0 M := by
    intro k hk
    obtain ⟨hk0,hkK⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Ioc.mpr ⟨hk0,by dsimp [M];omega⟩
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, minProfileTerm N k := Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun k _ _ => minProfileTerm_nonneg N k)
    _ = (∑ k ∈ Ioc 0 N, minProfileTerm N k)+(∑ k ∈ Ioc N M, minProfileTerm N k) := by
      rw [hUnion,Finset.sum_union hDis]
    _ ≤ _ := by linarith

#print axioms minProfileTerm_le_one
#print axioms min_profile_weight_partial_bound

end
end RicciVerification.L1Perimeter
