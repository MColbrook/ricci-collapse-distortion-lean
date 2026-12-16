module

public import RicciVerification.L1IntegerBoxHorizontal
public import RicciVerification.L1IntegerBoxPerimeter
public import RicciVerification.L1GlobalIsoperimetry
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Complete genuine discrete source-box geometry needed for the NY
regular-boundary reduction: actual word containment, true sixth-power
cardinality, true fifth-power horizontal perimeter and the true all-scale
weighted vertical profile. This is a proved supplier for coordinate
boxes only; no arbitrary-cut NY/corona conclusion is asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Actual box cardinality has sixth-power growth at every positive
integer radius, with one explicit absolute pair of constants. -/
theorem integerBox_card_growth {r : ℕ} (hr : 1 ≤ r) :
    r^6 ≤ (integerBox 2 r).card ∧ (integerBox 2 r).card ≤ 243*r^6 := by
  have hCard : (integerBox 2 r).card=(2*r+1)^4*(2*r^2+1) := by simpa using integerBox_card 2 r
  rw [hCard]
  constructor
  · calc
      r^6=r^4*r^2 := by ring
      _ ≤ (2*r+1)^4*(2*r^2+1) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (by nlinarith)
  · have hH : 2*r+1 ≤ 3*r := by omega
    have hZ : 2*r^2+1 ≤ 3*r^2 := by nlinarith
    calc
      _ ≤ (3*r)^4*(3*r^2) := by gcongr
      _ = _ := by ring

/-- Actual horizontal box perimeter also has a genuine fifth-power
LOWER bound, deduced from the proved actual global cut isoperimetry. -/
theorem integerBox_horizontal_perimeter_lower {r : ℕ} (hr : 1 ≤ r) :
    r^5 ≤ 256*horizontalBoundaryCard (integerBox 2 r) := by
  have hCard := (integerBox_card_growth hr).1
  have hIso := source_hfive_global_isoperimetry (integerBox 2 r)
  have hRoot : (r^5)^6 ≤ (256*horizontalBoundaryCard (integerBox 2 r))^6 := by
    calc
      (r^5)^6=(r^6)^5 := by ring
      _ ≤ ((integerBox 2 r).card)^5 := Nat.pow_le_pow_left hCard 5
      _ ≤ 17592186044416*(horizontalBoundaryCard (integerBox 2 r))^6 := hIso
      _ ≤ 256^6*(horizontalBoundaryCard (integerBox 2 r))^6 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide)).mp hRoot

/-- Genuine discrete coordinate-box supplier, with all constants fixed
before every source lattice center and positive integer radius. Every
perimeter and word ball below is actual; no comparison is a premise. -/
theorem source_integer_box_geometry (a : Point 2) {r : ℕ} (hr : 1 ≤ r) :
    leftWordBall a r ⊆ a • integerBox 2 r ∧
      a • integerBox 2 r ⊆ leftWordBall a (14*r) ∧
      r^6 ≤ (a • integerBox 2 r).card ∧ (a • integerBox 2 r).card ≤ 243*r^6 ∧
      r^5 ≤ 256*horizontalBoundaryCard (a • integerBox 2 r) ∧
      horizontalBoundaryCard (a • integerBox 2 r) ≤ 6048*r^5 ∧
      ∀ K : ℕ, ‖cutVerticalVector (a • integerBox 2 r) K‖ ≤ 486*(r : ℝ)^5 := by
  have hInner : wordBallFinset 2 r ⊆ integerBox 2 r := by
    intro q hq
    exact (mem_integerBox q).mpr (wordBall_coordinate_bounds ((mem_wordBallFinset q).mp hq))
  have hOuter : integerBox 2 r ⊆ wordBallFinset 2 (14*r) := by
    intro q hq
    exact (mem_wordBallFinset q).mpr (integerBox_mem_wordBall hr hq)
  have hI : leftWordBall a r ⊆ a • integerBox 2 r := by
    rw [leftWordBall_eq_smul]
    exact Finset.smul_finset_subset_smul_finset_iff.mpr hInner
  have hO : a • integerBox 2 r ⊆ leftWordBall a (14*r) := by
    rw [leftWordBall_eq_smul]
    exact Finset.smul_finset_subset_smul_finset_iff.mpr hOuter
  have hCard := integerBox_card_growth hr
  refine ⟨hI,hO,?_,?_,?_,translated_integerBox_horizontal_perimeter_bound a hr,?_⟩
  · simpa only [Finset.card_smul_finset] using hCard.1
  · simpa only [Finset.card_smul_finset] using hCard.2
  · simpa only [horizontalBoundaryCard_left_smul] using integerBox_horizontal_perimeter_lower hr
  · intro K
    exact translated_integerBox_vertical_perimeter_bound a hr K

#print axioms integerBox_card_growth
#print axioms integerBox_horizontal_perimeter_lower
#print axioms source_integer_box_geometry

end
end RicciVerification.L1Perimeter
