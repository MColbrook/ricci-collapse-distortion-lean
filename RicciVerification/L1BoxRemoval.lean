module

public import RicciVerification.L1IntegerBoxGeometry
public import RicciVerification.L1CutLocalizationPerimeter
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine high-density box removal for EVERY finite source H5 cut.
The removed region is the actual coordinate box, with proved horizontal
and all-scale vertical perimeter. Each bad ball pays a strict R^5 charge
by actual integer horizontal-perimeter decrease; every vertical error is
its true localized cut profile plus the proved box term. This is only the
upper-density branch, not the complete NY regular-boundary reduction. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Actual unconditional horizontal removal comparison, before any
minimality, regularity or large-energy condition is invoked. -/
theorem horizontal_remove_comparison {m : ℕ} (A S T : Finset (Point m))
    (hT : ∀ x ∈ T, ∀ s : Letter m, x ∈ S ∧ x*s.value ∈ S) :
    (horizontalBoundaryCard (A\S) : ℝ)+
      (∑ x ∈ T, ∑ s : Letter m, |cutIndicator A (x*s.value)-cutIndicator A x|) ≤
        (horizontalBoundaryCard A : ℝ)+(horizontalBoundaryCard S : ℝ) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    local_cut_remove_comparison A S T s.value (fun x hx => hT x hx s))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hb
  have hsum (C : Finset (Point m)) : (∑ s : Letter m, (rightBoundaryCard C s.value : ℝ))=
      (horizontalBoundaryCard C : ℝ) := by simp [horizontalBoundaryCard]
  rw [hsum,hsum,hsum,Finset.sum_comm] at hb
  linarith

def boxRemovalRegion (a : Point 2) (R : ℕ) : Finset (Point 2) := a • integerBox 2 (R+1)
def boxRemove (A : Finset (Point 2)) (a : Point 2) (R : ℕ) : Finset (Point 2) :=
  A\boxRemovalRegion a R

/-- Actual box removal has the correct horizontal budget at every source
center and every positive integer scale, for arbitrary original cuts. -/
theorem box_remove_horizontal_comparison (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R) :
    (horizontalBoundaryCard (boxRemove A a R) : ℝ)+leftHorizontalEnergy (cutIndicator A) a R ≤
      (horizontalBoundaryCard A : ℝ)+193536*(R : ℝ)^5 := by
  have hInner : leftWordBall a (R+1) ⊆ boxRemovalRegion a R :=
    (source_integer_box_geometry a (r := R+1) (show 1 ≤ R+1 by omega)).1
  have hT (x : Point 2) (hx : x ∈ leftWordBall a R) (s : Letter 2) :
      x ∈ boxRemovalRegion a R ∧ x*s.value ∈ boxRemovalRegion a R := by
    have hb := (mem_leftWordBall a x).mp hx
    refine ⟨hInner ((mem_leftWordBall a x).mpr (wordBall_mono (by omega) hb)),?_⟩
    apply hInner
    apply (mem_leftWordBall a _).mpr
    have hs : s.value ∈ wordBall 2 1 := ⟨[s],by simp,by simp⟩
    simpa only [mul_assoc] using mul_mem_wordBall hb hs
  have hp := horizontal_remove_comparison A (boxRemovalRegion a R) (leftWordBall a R) hT
  have hPerNat : horizontalBoundaryCard (boxRemovalRegion a R) ≤ 193536*R^5 := by
    have h := translated_integerBox_horizontal_perimeter_bound a (r := R+1) (show 1 ≤ R+1 by omega)
    change horizontalBoundaryCard (boxRemovalRegion a R) ≤ 6048*(R+1)^5 at h
    calc
      _ ≤ 6048*(R+1)^5 := h
      _ ≤ 6048*(2*R)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
      _ = _ := by ring
  have hPer : (horizontalBoundaryCard (boxRemovalRegion a R) : ℝ) ≤ 193536*(R : ℝ)^5 := by
    exact_mod_cast hPerNat
  have hEnergy : leftHorizontalEnergy (cutIndicator A) a R=
      ∑ x ∈ leftWordBall a R, ∑ s : Letter 2, |cutIndicator A (x*s.value)-cutIndicator A x| := by
    simp only [leftHorizontalEnergy,Real.norm_eq_abs]
  rw [←hEnergy] at hp
  exact hp.trans (add_le_add (le_refl _) hPer)

/-- A real overly dense source ball admits a DETERMINISTIC actual box
removal with strict integer perimeter drop paying193536 R^5. -/
theorem box_remove_perimeter_decrease (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R)
    (hBad : 387072*(R : ℝ)^5 < leftHorizontalEnergy (cutIndicator A) a R) :
    horizontalBoundaryCard (boxRemove A a R)+193536*R^5 < horizontalBoundaryCard A := by
  have hp := box_remove_horizontal_comparison A a hR
  have hGain : (horizontalBoundaryCard (boxRemove A a R) : ℝ)+193536*(R : ℝ)^5 <
      (horizontalBoundaryCard A : ℝ) := by linarith
  exact_mod_cast hGain

/-- Exact actual local-profile transfer for each real box removal, with
its TRUE all-scale box error bounded uniformly before every truncation. -/
theorem box_remove_vertical_transfer (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R) (K : ℕ) :
    ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (boxRemove A a R) K‖+
      ‖localCutVerticalVector A (boxRemovalRegion a R) K‖+15552*(R : ℝ)^5 := by
  have hp := cutVertical_remove_step_le A (boxRemovalRegion a R) K
  have hb := translated_integerBox_vertical_perimeter_bound a (r := R+1) (show 1 ≤ R+1 by omega) K
  change ‖cutVerticalVector (boxRemovalRegion a R) K‖ ≤ 486*((R+1 : ℕ) : ℝ)^5 at hb
  have hRReal : ((R+1 : ℕ) : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast (show R+1 ≤ 2*R by omega)
  have hBox : ‖cutVerticalVector (boxRemovalRegion a R) K‖ ≤ 15552*(R : ℝ)^5 := by
    calc
      _ ≤ 486*((R+1 : ℕ) : ℝ)^5 := hb
      _ ≤ 486*(2*(R : ℝ))^5 := by gcongr
      _ = _ := by ring
  exact hp.trans (add_le_add (le_refl _) hBox)

#print axioms horizontal_remove_comparison
#print axioms box_remove_horizontal_comparison
#print axioms box_remove_perimeter_decrease
#print axioms box_remove_vertical_transfer

end
end RicciVerification.L1Perimeter
