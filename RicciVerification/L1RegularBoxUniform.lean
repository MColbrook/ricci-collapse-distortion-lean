module

public import RicciVerification.L1RegularBoxReduction

/-! Absolute constants are chosen BEFORE every actual finite source H5
cut and every truncation. This is the unconditional finite regular-box
reduction, retaining the actual localized vertical profiles. The missing
uniform intrinsic-corona estimate for these profiles is not asserted. -/
@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Finset
open scoped Pointwise
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

 theorem source_uniform_regular_box_reduction :
    ∃ (D C : ℕ), ∀ A : Finset (Point 2), ∃ steps : List RegularBoxLabel,
      steps.length≤horizontalBoundaryCard A ∧
      regularBoxCost steps≤C*horizontalBoundaryCard A ∧
      (∀ q ∈ steps, 1≤q.2.2 ∧ SourceRegularThrough q.1 D (14*q.2.2)) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ regularBoxLocalSum steps K+
        486*((C*horizontalBoundaryCard A : ℕ) : ℝ) := by
  refine ⟨regularBoxCoefficient boundaryDensityThreshold,regularBoxCharge boundaryDensityThreshold,?_⟩
  intro A
  obtain ⟨steps,hChain,hLength,hCost,hReg,hVertical⟩ :=
    source_cut_regular_box_reduction A (B := boundaryDensityThreshold) le_rfl
  exact ⟨steps,hLength,hCost,hReg,hVertical⟩

#print axioms source_uniform_regular_box_reduction
end
end RicciVerification.L1Perimeter
