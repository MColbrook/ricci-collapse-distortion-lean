module

public import RicciVerification.L1CutVerticalVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine finite-cut vertical localization and modification estimates,
the discrete algebraic ingredient corresponding to NY Lemma24. Actual
intersections/fillings are bounded by the actual local vertical profile
plus the region's actual global profile. No all-cut NY, regularity or
corona assertion is an input. Every finite truncation is retained. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section LocalPerimeter
variable {G : Type*} [Group G] [DecidableEq G]

def rightLocalCutPerimeter (A T : Finset G) (g : G) : ℝ :=
  ∑ x ∈ T, |cutIndicator A (x*g)-cutIndicator A x|

lemma rightLocalCutPerimeter_nonneg (A T : Finset G) (g : G) :
    0 ≤ rightLocalCutPerimeter A T g := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma cut_localized_distance_le (A T : Finset G) (g x : G) :
    (|cutIndicator (A∩T) (x*g)-cutIndicator (A∩T) x| ≤
      (if x ∈ T then |cutIndicator A (x*g)-cutIndicator A x| else 0)+
        |cutIndicator T (x*g)-cutIndicator T x|) ∧
    (|cutIndicator (T\A) (x*g)-cutIndicator (T\A) x| ≤
      (if x ∈ T then |cutIndicator A (x*g)-cutIndicator A x| else 0)+
        |cutIndicator T (x*g)-cutIndicator T x|) := by
  by_cases hxA : x ∈ A <;> by_cases hyA : x*g ∈ A <;>
    by_cases hxT : x ∈ T <;> by_cases hyT : x*g ∈ T <;>
    norm_num [cutIndicator,hxA,hyA,hxT,hyT]

/-- Genuine whole-group intersection/filling bounds with the ACTUAL
finite local profile as the only local term. -/
theorem right_localized_boundary_le (A T : Finset G) (g : G) :
    ((rightBoundaryCard (A∩T) g : ℝ) ≤ rightLocalCutPerimeter A T g+(rightBoundaryCard T g : ℝ)) ∧
    ((rightBoundaryCard (T\A) g : ℝ) ≤ rightLocalCutPerimeter A T g+(rightBoundaryCard T g : ℝ)) := by
  let f (x : G) : ℝ := if x ∈ T then |cutIndicator A (x*g)-cutIndicator A x| else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := T) (fun x hx => by simp [f,hx])
  have hfSum : (∑' x : G, f x)=rightLocalCutPerimeter A T g := by
    rw [tsum_eq_sum (s := T) (fun x hx => by simp [f,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp only [f,ite_eq_left hx]
  have hT := right_cut_distance_summable T g
  have hInter := Summable.tsum_le_tsum (fun x => (cut_localized_distance_le A T g x).1)
    (right_cut_distance_summable (A∩T) g) (hf.add hT)
  have hDiff := Summable.tsum_le_tsum (fun x => (cut_localized_distance_le A T g x).2)
    (right_cut_distance_summable (T\A) g) (hf.add hT)
  rw [Summable.tsum_add hf hT,hfSum] at hInter hDiff
  simp only [right_cut_distance_eq_boundary] at hInter hDiff
  exact ⟨hInter,hDiff⟩

end LocalPerimeter

open RicciVerification.Lattice

def localCutVerticalVector {m : ℕ} (A T : Finset (Point m)) (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k => rightLocalCutPerimeter A T (central m ((k.val+1 : ℕ) : ℤ))/
    ((k.val+1 : ℕ) : ℝ)

lemma localCutVerticalVector_nonneg {m : ℕ} (A T : Finset (Point m)) (K : ℕ) (k : Fin K) :
    0 ≤ localCutVerticalVector A T K k :=
  div_nonneg (rightLocalCutPerimeter_nonneg _ _ _) (Nat.cast_nonneg _)

/-- The actual local vector norm equals the precise finite weighted
local vertical-perimeter expression, with the original right orientation. -/
theorem localCutVerticalVector_norm_sq {m : ℕ} (A T : Finset (Point m)) (K : ℕ) :
    ‖localCutVerticalVector A T K‖^2=∑ k ∈ Finset.Ioc 0 K,
      (rightLocalCutPerimeter A T (central m (k : ℤ)))^2/(k : ℝ)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [localCutVerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,div_pow]
  let u (k : ℕ) : ℝ := (rightLocalCutPerimeter A T (central m (k : ℤ)))^2/(k : ℝ)^2
  change (∑ k : Fin K, u (k.val+1))=∑ k ∈ Finset.Ioc 0 K, u k
  rw [←Finset.sum_range (fun k => u (k+1))]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

/-- Genuine finite-truncation vertical perimeter of an actual cut
intersection is bounded by the actual localized profile and region. -/
theorem cutVertical_intersection_norm_le {m : ℕ} (A T : Finset (Point m)) (K : ℕ) :
    ‖cutVerticalVector (A∩T) K‖ ≤ ‖localCutVerticalVector A T K‖+‖cutVerticalVector T K‖ := by
  have hDom : ‖cutVerticalVector (A∩T) K‖ ≤ ‖localCutVerticalVector A T K+cutVerticalVector T K‖ := by
    apply finite_ltwo_norm_mono _ _ (cutVerticalVector_nonneg (A∩T) K)
    intro k
    simp only [cutVerticalVector,localCutVerticalVector,PiLp.toLp_apply,PiLp.add_apply]
    rw [←add_div]
    exact div_le_div_of_nonneg_right
      (right_localized_boundary_le A T (central m ((k.val+1 : ℕ) : ℤ))).1 (Nat.cast_nonneg _)
  exact hDom.trans (norm_add_le _ _)

/-- The same genuine localization bound holds for the actual finite
exterior part used by a filling modification. -/
theorem cutVertical_exterior_norm_le {m : ℕ} (A T : Finset (Point m)) (K : ℕ) :
    ‖cutVerticalVector (T\A) K‖ ≤ ‖localCutVerticalVector A T K‖+‖cutVerticalVector T K‖ := by
  have hDom : ‖cutVerticalVector (T\A) K‖ ≤ ‖localCutVerticalVector A T K+cutVerticalVector T K‖ := by
    apply finite_ltwo_norm_mono _ _ (cutVerticalVector_nonneg (T\A) K)
    intro k
    simp only [cutVerticalVector,localCutVerticalVector,PiLp.toLp_apply,PiLp.add_apply]
    rw [←add_div]
    exact div_le_div_of_nonneg_right
      (right_localized_boundary_le A T (central m ((k.val+1 : ℕ) : ℤ))).2 (Nat.cast_nonneg _)
  exact hDom.trans (norm_add_le _ _)

/-- A real removal step changes vertical perimeter by at most the
actual local cut profile plus the actual region perimeter. -/
theorem cutVertical_remove_step_le {m : ℕ} (A T : Finset (Point m)) (K : ℕ) :
    ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (A\T) K‖+
      ‖localCutVerticalVector A T K‖+‖cutVerticalVector T K‖ := by
  have h := cutVerticalVector_symmDiff_norm_le (A\T) (A∩T) K
  have hEq : (A\T)∆(A∩T)=A := by ext x;simp only [Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_inter];tauto
  rw [hEq] at h
  have hl := cutVertical_intersection_norm_le A T K
  linarith

/-- A real filling step obeys the same exact finite-truncation error
bound, without finite-complement assumptions. -/
theorem cutVertical_fill_step_le {m : ℕ} (A T : Finset (Point m)) (K : ℕ) :
    ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (A∪T) K‖+
      ‖localCutVerticalVector A T K‖+‖cutVerticalVector T K‖ := by
  have h := cutVerticalVector_symmDiff_norm_le (A∪T) (T\A) K
  have hEq : (A∪T)∆(T\A)=A := by ext x;simp only [Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_union];tauto
  rw [hEq] at h
  have hl := cutVertical_exterior_norm_le A T K
  linarith

#print axioms right_localized_boundary_le
#print axioms localCutVerticalVector_norm_sq
#print axioms cutVertical_intersection_norm_le
#print axioms cutVertical_exterior_norm_le
#print axioms cutVertical_remove_step_le
#print axioms cutVertical_fill_step_le

end
end RicciVerification.L1Perimeter
