module

public import RicciVerification.L1RegularBoxStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Finite regular-box reduction of every genuine finite H5 cut.
Strict actual integer perimeter descent constructs a chain ending at
the empty cut. All actual intermediate localized vertical profiles are
retained and every radius charge is paid. The uniform regular-patch
vertical estimate, hence the intrinsic corona/NY theorem, is separate. -/
@[expose] public section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev RegularBoxLabel := Finset (Point 2) × (Point 2 × ℕ)
def regularBoxCost (steps : List RegularBoxLabel) : ℕ :=
  (steps.map (fun q => q.2.2^5)).sum
def regularBoxLocalSum (steps : List RegularBoxLabel) (K : ℕ) : ℝ :=
  (steps.map (fun q => ‖localCutVerticalVector q.1 (q.2.1 • integerBox 2 q.2.2) K‖)).sum

/-- The genuine chain records actual remove/fill operations and their
proved quantitative properties. The unconditional existence theorem
below constructs every record using the four exhaustive failure cases. -/
inductive RegularBoxChain (B : ℕ) : Finset (Point 2) → List RegularBoxLabel → Prop
  | nil : RegularBoxChain B ∅ []
  | cons {A A' : Finset (Point 2)} {a : Point 2} {r : ℕ} {steps : List RegularBoxLabel}
      (hr : 1≤r)
      (hMod : A'=A\(a • integerBox 2 r) ∨ A'=A∪(a • integerBox 2 r))
      (hDec : horizontalBoundaryCard A'<horizontalBoundaryCard A)
      (hPaid : r^5≤regularBoxCharge B*(horizontalBoundaryCard A-horizontalBoundaryCard A'))
      (hReg : SourceRegularThrough A (regularBoxCoefficient B) (14*r))
      (hVertical : ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector A' K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5)
      (tail : RegularBoxChain B A' steps) :
      RegularBoxChain B A ((A,(a,r))::steps)

/-- All actual box radii are paid by the ORIGINAL true source perimeter. -/
theorem RegularBoxChain.budget {B : ℕ} {A : Finset (Point 2)} {steps : List RegularBoxLabel}
    (h : RegularBoxChain B A steps) :
    regularBoxCost steps≤regularBoxCharge B*horizontalBoundaryCard A := by
  induction h with
  | nil => simp [regularBoxCost]
  | @cons A A' a r steps hr hMod hDec hPaid hReg hVertical tail ih =>
    simp only [regularBoxCost,List.map_cons,List.sum_cons] at *
    calc
      r^5+(List.map (fun q : RegularBoxLabel => q.2.2^5) steps).sum ≤
          regularBoxCharge B*(horizontalBoundaryCard A-horizontalBoundaryCard A')+
            regularBoxCharge B*horizontalBoundaryCard A' := Nat.add_le_add hPaid ih
      _ = regularBoxCharge B*((horizontalBoundaryCard A-horizontalBoundaryCard A')+
            horizontalBoundaryCard A') := by ring
      _ = _ := by rw [Nat.sub_add_cancel hDec.le]

/-- Every stored old cut is truly regular on a word ball containing its
entire actual modification box. -/
theorem RegularBoxChain.regular {B : ℕ} {A : Finset (Point 2)} {steps : List RegularBoxLabel}
    (h : RegularBoxChain B A steps) :
    ∀ q ∈ steps, 1≤q.2.2 ∧ SourceRegularThrough q.1 (regularBoxCoefficient B) (14*q.2.2) := by
  induction h with
  | nil => simp
  | @cons A A' a r steps hr hMod hDec hPaid hReg hVertical tail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hr,hReg⟩
    · exact ih q hq

/-- The chain length is finite and bounded by true integer perimeter. -/
theorem RegularBoxChain.length_le {B : ℕ} {A : Finset (Point 2)} {steps : List RegularBoxLabel}
    (h : RegularBoxChain B A steps) : steps.length≤horizontalBoundaryCard A := by
  induction h with
  | nil => simp
  | @cons A A' a r steps hr hMod hDec hPaid hReg hVertical tail ih =>
    simp only [List.length_cons]
    exact Nat.succ_le_of_lt (ih.trans_lt hDec)

lemma cutVerticalVector_empty (m K : ℕ) : cutVerticalVector (∅ : Finset (Point m)) K=0 := by
  apply PiLp.ext
  intro k
  simp [cutVerticalVector,rightBoundaryCard]

/-- Exact all-truncation transfer retains every genuine old-cut local
profile and the proved box term, without substituting a corona estimate. -/
theorem RegularBoxChain.vertical_transfer {B : ℕ} {A : Finset (Point 2)} {steps : List RegularBoxLabel}
    (h : RegularBoxChain B A steps) (K : ℕ) :
    ‖cutVerticalVector A K‖ ≤ regularBoxLocalSum steps K+486*(regularBoxCost steps : ℝ) := by
  induction h with
  | nil => simp [cutVerticalVector_empty,regularBoxLocalSum,regularBoxCost]
  | @cons A A' a r steps hr hMod hDec hPaid hReg hVertical tail ih =>
    have hs := hVertical K
    simp only [regularBoxLocalSum,regularBoxCost,List.map_cons,List.sum_cons] at *
    push_cast at *
    linarith only [hs,ih]

/-- EVERY actual finite source H5 cut has a real finite regular-box chain
ending at the empty cut, chosen before every vertical truncation. -/
theorem exists_regular_source_box_chain (A : Finset (Point 2)) {B : ℕ}
    (hB : boundaryDensityThreshold≤B) : ∃ steps, RegularBoxChain B A steps := by
  classical
  have hAll (n : ℕ) : ∀ A : Finset (Point 2), horizontalBoundaryCard A=n →
      ∃ steps, RegularBoxChain B A steps := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hP
      by_cases hA : A.Nonempty
      · obtain ⟨a,r,A',hr,hMod,hDec,hPaid,hReg,hVertical⟩ :=
          exists_regular_source_box_step A hA hB
        have hLess : horizontalBoundaryCard A'<n := hDec.trans_eq hP
        obtain ⟨steps,htail⟩ := ih (horizontalBoundaryCard A') hLess A' rfl
        exact ⟨(A,(a,r))::steps,RegularBoxChain.cons hr hMod hDec hPaid hReg hVertical htail⟩
      · have hEmpty : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst A
        exact ⟨[],RegularBoxChain.nil⟩
  exact hAll (horizontalBoundaryCard A) A rfl

/-- Unconditional paid regular-patch decomposition, with actual old cuts
and actual local profiles. No NY conclusion is assumed or asserted. -/
theorem source_cut_regular_box_reduction (A : Finset (Point 2)) {B : ℕ}
    (hB : boundaryDensityThreshold≤B) :
    ∃ steps : List RegularBoxLabel,
      RegularBoxChain B A steps ∧
      steps.length≤horizontalBoundaryCard A ∧
      regularBoxCost steps≤regularBoxCharge B*horizontalBoundaryCard A ∧
      (∀ q ∈ steps, 1≤q.2.2 ∧ SourceRegularThrough q.1 (regularBoxCoefficient B) (14*q.2.2)) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ regularBoxLocalSum steps K+
        486*((regularBoxCharge B*horizontalBoundaryCard A : ℕ) : ℝ) := by
  obtain ⟨steps,h⟩ := exists_regular_source_box_chain A hB
  refine ⟨steps,h,h.length_le,h.budget,h.regular,?_⟩
  intro K
  have hc : (regularBoxCost steps : ℝ)≤((regularBoxCharge B*horizontalBoundaryCard A : ℕ) : ℝ) :=
    by exact_mod_cast h.budget
  have hcm : 486*(regularBoxCost steps : ℝ)≤486*((regularBoxCharge B*horizontalBoundaryCard A : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hc (by norm_num)
  exact (h.vertical_transfer K).trans (add_le_add (le_refl _) hcm)

#print axioms RegularBoxChain.budget
#print axioms RegularBoxChain.regular
#print axioms RegularBoxChain.length_le
#print axioms cutVerticalVector_empty
#print axioms RegularBoxChain.vertical_transfer
#print axioms exists_regular_source_box_chain
#print axioms source_cut_regular_box_reduction
end
end RicciVerification.L1Perimeter
