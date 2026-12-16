module

public import RicciVerification.L1RegularScaleExtension
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Genuine explicit bad-scale witness for EVERY nonempty finite source
H5 cut. The actual first failing scale is constructed, all smaller
scales are genuinely regular, its endpoint is regular with a fixed
coefficient increase, and one of the four ACTUAL inequalities fails.
No failure witness, scale choice or regularity conclusion is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

lemma sourceRegularThrough_of_previous_endpoint (A : Finset (Point 2)) (B R : ℕ)
    (hPrior : SourceRegularThrough A B (R-1))
    (hIn : ∀ a ∈ A, R^6 ≤ B^6*localCutVolume A a R)
    (hOut : ∀ a ∉ A, R^6 ≤ B^6*localOutsideVolume A a R)
    (hUp : ∀ a : Point 2, leftHorizontalEnergy (cutIndicator A) a R ≤ (B : ℝ)^5*(R : ℝ)^5)
    (hLow : ∀ (a : Point 2) (s : Letter 2), a ∈ A → a*s.value ∉ A →
      (R : ℝ)^5 ≤ (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R) :
    SourceRegularThrough A B R := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrR
    by_cases h : r ≤ R-1
    · exact hPrior.1 a ha r hr h
    · have he : r=R := by omega
      simpa only [he] using hIn a ha
  · intro a ha r hr hrR
    by_cases h : r ≤ R-1
    · exact hPrior.2.1 a ha r hr h
    · have he : r=R := by omega
      simpa only [he] using hOut a ha
  · intro a r hr hrR
    by_cases h : r ≤ R-1
    · exact hPrior.2.2.1 a r hr h
    · have he : r=R := by omega
      simpa only [he] using hUp a
  · intro a s ha has r hr hrR
    by_cases h : r ≤ R-1
    · exact hPrior.2.2.2 a s ha has r hr h
    · have he : r=R := by omega
      simpa only [he] using hLow a s ha has

/-- The first failure has an ACTUAL center or crossing edge and one of
the four explicit inequalities, at the exact failing radius itself. -/
theorem source_first_failure_witness (A : Finset (Point 2)) (B R : ℕ)
    (hPrior : SourceRegularThrough A B (R-1)) (hBad : ¬SourceRegularThrough A B R) :
    (∃ a ∈ A, B^6*localCutVolume A a R < R^6) ∨
    (∃ a ∉ A, B^6*localOutsideVolume A a R < R^6) ∨
    (∃ a : Point 2, (B : ℝ)^5*(R : ℝ)^5 < leftHorizontalEnergy (cutIndicator A) a R) ∨
    (∃ (a : Point 2) (s : Letter 2), a ∈ A ∧ a*s.value ∉ A ∧
      (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R < (R : ℝ)^5) := by
  classical
  have hNot : ¬((∀ a ∈ A, R^6 ≤ B^6*localCutVolume A a R) ∧
      (∀ a ∉ A, R^6 ≤ B^6*localOutsideVolume A a R) ∧
      (∀ a : Point 2, leftHorizontalEnergy (cutIndicator A) a R ≤ (B : ℝ)^5*(R : ℝ)^5) ∧
      (∀ (a : Point 2) (s : Letter 2), a ∈ A → a*s.value ∉ A →
        (R : ℝ)^5 ≤ (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R)) := by
    intro h
    exact hBad (sourceRegularThrough_of_previous_endpoint A B R hPrior h.1 h.2.1 h.2.2.1 h.2.2.2)
  push Not at hNot
  by_cases hIn : ∀ a ∈ A, R^6 ≤ B^6*localCutVolume A a R
  · by_cases hOut : ∀ a ∉ A, R^6 ≤ B^6*localOutsideVolume A a R
    · by_cases hUp : ∀ a : Point 2, leftHorizontalEnergy (cutIndicator A) a R ≤ (B : ℝ)^5*(R : ℝ)^5
      · exact Or.inr (Or.inr (Or.inr (hNot hIn hOut hUp)))
      · push Not at hUp
        exact Or.inr (Or.inr (Or.inl hUp))
    · push Not at hOut
      exact Or.inr (Or.inl hOut)
  · push Not at hIn
    exact Or.inl hIn

/-- Actual source first-bad-scale selection, endpoint regularity and
explicit bad-center witness, with the dimension-correct B^6/B^5 relation. -/
theorem exists_source_first_bad_regular_witness (A : Finset (Point 2)) (hA : A.Nonempty)
    {B : ℕ} (hB : 8 ≤ B) :
    ∃ R : ℕ, B<R ∧ SourceRegularThrough A B (R-1) ∧
      SourceRegularThrough A (regularityBoost B) R ∧
      ((∃ a ∈ A, B^6*localCutVolume A a R < R^6) ∨
       (∃ a ∉ A, B^6*localOutsideVolume A a R < R^6) ∨
       (∃ a : Point 2, (B : ℝ)^5*(R : ℝ)^5 < leftHorizontalEnergy (cutIndicator A) a R) ∨
       (∃ (a : Point 2) (s : Letter 2), a ∈ A ∧ a*s.value ∉ A ∧
         (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R < (R : ℝ)^5)) := by
  obtain ⟨R,hR,hPrior,hBad,hReg⟩ := exists_source_first_bad_regular_endpoint A hA hB
  exact ⟨R,hR,hPrior,hReg,source_first_failure_witness A B R hPrior hBad⟩

#print axioms source_first_failure_witness
#print axioms exists_source_first_bad_regular_witness

end
end RicciVerification.L1Perimeter
