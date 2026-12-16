module

public import RicciVerification.L1BoxRadius
public import RicciVerification.L1CutLocalizationPerimeter
import Mathlib.Tactic.Linarith

/-! Genuine volume-sensitive removal/filling comparisons with captured
old horizontal energy. Both endpoints of every captured edge are proved
inside the actual modification region. The finite interior/exterior cut
perimeter then pays that old energy, while only the actual cut-side
crossing charge is spent. No density or decrease conclusion is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def finiteHorizontalCutEnergy {m : ℕ} (A T : Finset (Point m)) : ℝ :=
  ∑ x ∈ T, ∑ s : Letter m, |cutIndicator A (x*s.value)-cutIndicator A x|

/-- Genuine finite local horizontal energy never exceeds the actual
whole-cut horizontal perimeter, for arbitrary finite sampling regions. -/
theorem finiteHorizontalCutEnergy_le_boundary {m : ℕ} (A T : Finset (Point m)) :
    finiteHorizontalCutEnergy A T ≤ (horizontalBoundaryCard A : ℝ) := by
  unfold finiteHorizontalCutEnergy horizontalBoundaryCard
  rw [Finset.sum_comm]
  simp only [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro s hs
  calc
    _ ≤ ∑' x : Point m, |cutIndicator A (x*s.value)-cutIndicator A x| :=
      Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (right_cut_distance_summable A s.value)
    _ = _ := right_cut_distance_eq_boundary A s.value

/-- If BOTH endpoints are inside the actual region, interior and finite
exterior cuts preserve every captured old indicator increment in norm. -/
theorem finite_captured_energy_le {m : ℕ} (A S T : Finset (Point m))
    (hEnds : ∀ x ∈ T, ∀ s : Letter m, x ∈ S ∧ x*s.value ∈ S) :
    (finiteHorizontalCutEnergy A T ≤ (horizontalBoundaryCard (A∩S) : ℝ)) ∧
    (finiteHorizontalCutEnergy A T ≤ (horizontalBoundaryCard (S\A) : ℝ)) := by
  have hOne (x : Point m) (hx : x ∈ T) (s : Letter m) :
      (|cutIndicator A (x*s.value)-cutIndicator A x|=|cutIndicator (A∩S) (x*s.value)-cutIndicator (A∩S) x|) ∧
      (|cutIndicator A (x*s.value)-cutIndicator A x|=|cutIndicator (S\A) (x*s.value)-cutIndicator (S\A) x|) := by
    obtain ⟨hxS,hyS⟩ := hEnds x hx s
    by_cases hxA : x ∈ A <;> by_cases hyA : x*s.value ∈ A <;>
      norm_num [cutIndicator,hxS,hyS,hxA,hyA]
  have hInter : finiteHorizontalCutEnergy A T=finiteHorizontalCutEnergy (A∩S) T := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_congr rfl fun s _ => (hOne x hx s).1
  have hExt : finiteHorizontalCutEnergy A T=finiteHorizontalCutEnergy (S\A) T := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_congr rfl fun s _ => (hOne x hx s).2
  exact ⟨hInter ▸ finiteHorizontalCutEnergy_le_boundary (A∩S) T,
    hExt ▸ finiteHorizontalCutEnergy_le_boundary (S\A) T⟩

/-- Actual removal pays for captured old edge energy and spends only
TWICE the actual interior-side region crossing charge. -/
theorem volume_sensitive_remove_comparison {m : ℕ} (A S T : Finset (Point m))
    (hEnds : ∀ x ∈ T, ∀ s : Letter m, x ∈ S ∧ x*s.value ∈ S) :
    (horizontalBoundaryCard (A\S) : ℝ)+finiteHorizontalCutEnergy A T ≤
      (horizontalBoundaryCard A : ℝ)+2*(horizontalRegionCrossCard A S : ℝ) := by
  have hCapture := (finite_captured_energy_le A S T hEnds).1
  have hSplit : (horizontalBoundaryCard (A∩S) : ℝ)+(horizontalBoundaryCard (A\S) : ℝ) ≤
      (horizontalBoundaryCard A : ℝ)+2*(horizontalRegionCrossCard A S : ℝ) := by
    exact_mod_cast horizontal_boundary_truncation_le A S
  linarith

/-- Actual filling uses the corresponding TRUE exterior-side charge,
without passing the infinite complement to any finite-cut theorem. -/
theorem volume_sensitive_fill_comparison {m : ℕ} (A S T : Finset (Point m))
    (hEnds : ∀ x ∈ T, ∀ s : Letter m, x ∈ S ∧ x*s.value ∈ S) :
    (horizontalBoundaryCard (A∪S) : ℝ)+finiteHorizontalCutEnergy A T ≤
      (horizontalBoundaryCard A : ℝ)+2*(horizontalExteriorCrossCard A S : ℝ) := by
  have hCapture := (finite_captured_energy_le A S T hEnds).2
  have hSplit : (horizontalBoundaryCard (S\A) : ℝ)+(horizontalBoundaryCard (A∪S) : ℝ) ≤
      (horizontalBoundaryCard A : ℝ)+2*(horizontalExteriorCrossCard A S : ℝ) := by
    exact_mod_cast horizontal_boundary_filling_le A S
  linarith

/-- Both endpoints of every real inner word-ball edge lie in the actual
coordinate box, whenever the explicit actual center/radius budget fits. -/
lemma box_captured_edge_endpoints (a b : Point 2) {L r N : ℕ}
    (hab : a⁻¹*b ∈ wordBall 2 L) (hN : L+r+1 ≤ N) :
    ∀ x ∈ leftWordBall b r, ∀ s : Letter 2,
      x ∈ a • integerBox 2 N ∧ x*s.value ∈ a • integerBox 2 N := by
  intro x hx s
  have hb := mul_mem_wordBall hab ((mem_leftWordBall b x).mp hx)
  have hxB : a⁻¹*x ∈ wordBall 2 (L+r) := by simpa only [mul_assoc,mul_inv_cancel_left] using hb
  refine ⟨(mem_left_integerBox a x).mpr ((mem_integerBox _).mpr
    (wordBall_coordinate_bounds (wordBall_mono (by omega) hxB))),?_⟩
  have hs : s.value ∈ wordBall 2 1 := ⟨[s],by simp,by simp⟩
  have hyB := wordBall_mono hN (mul_mem_wordBall hxB hs)
  apply (mem_left_integerBox a _).mpr
  apply (mem_integerBox _).mpr
  apply wordBall_coordinate_bounds
  simpa only [mul_assoc] using hyB

/-- The actual geometry discharges capture in the true coordinate box,
for both real removal and filling alternatives. -/
theorem box_volume_sensitive_comparisons (A : Finset (Point 2)) (a b : Point 2) {L r N : ℕ}
    (hab : a⁻¹*b ∈ wordBall 2 L) (hN : L+r+1 ≤ N) :
    ((horizontalBoundaryCard (A\(a • integerBox 2 N)) : ℝ)+leftHorizontalEnergy (cutIndicator A) b r ≤
      (horizontalBoundaryCard A : ℝ)+2*(horizontalRegionCrossCard A (a • integerBox 2 N) : ℝ)) ∧
    ((horizontalBoundaryCard (A∪(a • integerBox 2 N)) : ℝ)+leftHorizontalEnergy (cutIndicator A) b r ≤
      (horizontalBoundaryCard A : ℝ)+2*(horizontalExteriorCrossCard A (a • integerBox 2 N) : ℝ)) := by
  have hEnds := box_captured_edge_endpoints a b hab hN
  have hEnergy : finiteHorizontalCutEnergy A (leftWordBall b r)=leftHorizontalEnergy (cutIndicator A) b r := by
    simp only [finiteHorizontalCutEnergy,leftHorizontalEnergy,Real.norm_eq_abs]
  exact ⟨hEnergy ▸ volume_sensitive_remove_comparison A _ _ hEnds,
    hEnergy ▸ volume_sensitive_fill_comparison A _ _ hEnds⟩

#print axioms finiteHorizontalCutEnergy_le_boundary
#print axioms finite_captured_energy_le
#print axioms volume_sensitive_remove_comparison
#print axioms volume_sensitive_fill_comparison
#print axioms box_volume_sensitive_comparisons

end
end RicciVerification.L1Perimeter
