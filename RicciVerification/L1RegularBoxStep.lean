module

public import RicciVerification.L1RegularFailure
public import RicciVerification.L1RegularityDilation
public import RicciVerification.L1LowVolumeRemoval
public import RicciVerification.L1LowBoundaryRemoval
public import RicciVerification.L1BoxRemoval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real paid box step for EVERY nonempty source H5 cut. The actual
first bad scale has four exhaustive failure cases; the proved inside,
outside, upper-energy and lower-energy modifications discharge each.
The original cut is regular on the whole actual box-containing word
ball. This is a finite regular-boundary reduction, not a corona or NY
vertical inequality. -/
@[expose] public section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev regularBoxCoefficient (B : ℕ) := regularityDilate (regularityBoost B)
abbrev regularBoxCharge (B : ℕ) := 2097152*B^5

lemma regularBoxCoefficient_ge (B : ℕ) : B≤regularBoxCoefficient B := by
  have h1 : B≤regularityBoost B := by
    simpa only [one_mul] using Nat.mul_le_mul_right B (show 1≤ballRatioConstant+2 by omega)
  have h2 : regularityBoost B≤regularityDilate (regularityBoost B) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (regularityBoost B)
      (show 1≤ballRatioConstant^2+28 by omega)
  exact h1.trans h2

private lemma low_box_radius_charge {r N B P Q : ℕ} (hr : r≤2*N)
    (hPaid : N^5≤65536*B^5*(P-Q)) : r^5≤regularBoxCharge B*(P-Q) := by
  calc
    r^5≤(2*N)^5 := Nat.pow_le_pow_left hr 5
    _ = 32*N^5 := by ring
    _ ≤ 32*(65536*B^5*(P-Q)) := Nat.mul_le_mul_left 32 hPaid
    _ = _ := by unfold regularBoxCharge;ring

private lemma high_box_regular_radius {R : ℕ} (hR : 1≤R) : 14*(R+1)≤28*R := by omega

private lemma high_box_radius_charge {B R P Q : ℕ} (hR : 1≤R) (hB : 1≤B)
    (hGain : Q+193536*R^5<P) : (R+1)^5≤regularBoxCharge B*(P-Q) := by
  have hGainSmall : R^5≤P-Q := by omega
  have hBpow : 1≤B^5 := by simpa only [one_pow] using Nat.pow_le_pow_left hB 5
  have hCoef : 32≤regularBoxCharge B := by unfold regularBoxCharge;omega
  calc
    (R+1)^5≤(2*R)^5 := Nat.pow_le_pow_left (by omega) 5
    _ = 32*R^5 := by ring
    _ ≤ 32*(P-Q) := Nat.mul_le_mul_left 32 hGainSmall
    _ ≤ _ := Nat.mul_le_mul_right (P-Q) hCoef

/-- Actual strict perimeter descent with a common paid radius charge,
real old-cut regularity and simultaneous transfer of EVERY truncation.
Neither a bad scale nor any regularity supplier is an input. -/
theorem exists_regular_source_box_step (A : Finset (Point 2)) (hA : A.Nonempty)
    {B : ℕ} (hB : boundaryDensityThreshold≤B) :
    ∃ (a : Point 2) (r : ℕ) (A' : Finset (Point 2)),
      1≤r ∧ (A'=A\(a • integerBox 2 r) ∨ A'=A∪(a • integerBox 2 r)) ∧
      horizontalBoundaryCard A'<horizontalBoundaryCard A ∧
      r^5≤regularBoxCharge B*(horizontalBoundaryCard A-horizontalBoundaryCard A') ∧
      SourceRegularThrough A (regularBoxCoefficient B) (14*r) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector A' K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5 := by
  have hBLow : lowDensityThreshold≤B :=
    @Nat.le_trans lowDensityThreshold boundaryDensityThreshold B boundaryDensityThreshold_ge_low hB
  have hBM : 1000000≤B := lowDensityThreshold_ge_million.trans hBLow
  have h8 : 8≤B := Nat.le_trans (by decide : 8≤1000000) hBM
  have hB1 : 1≤B := Nat.le_trans (by decide : 1≤1000000) hBM
  have hBD := regularBoxCoefficient_ge B
  obtain ⟨R,hBR,hPrior,hEndpoint,hBad⟩ := exists_source_first_bad_regular_witness A hA h8
  have hSc := lowDensity_scale_bounds hBLow hBR.le
  have hN : 1≤lowDensityScale R := Nat.le_trans (by decide : 1≤1000) hSc.1
  rcases hBad with ⟨a,ha,hSmall⟩ | ⟨a,ha,hSmall⟩ | ⟨a,hUp⟩ | ⟨a,s,ha,has,hLow⟩
  · obtain ⟨r,hr0,hr1,hDec,hPaid,hReg,hVertical⟩ :=
      exists_low_inside_box_removal A a ha hBLow hBR.le hPrior hSmall
    exact ⟨a,r,A\(a • integerBox 2 r),hN.trans hr0,Or.inl rfl,hDec,
      low_box_radius_charge hr1 hPaid,sourceRegularThrough_const_mono hReg hBD,hVertical⟩
  · obtain ⟨r,hr0,hr1,hDec,hPaid,hReg,hVertical⟩ :=
      exists_low_outside_box_filling A a ha hBLow hBR.le hPrior hSmall
    exact ⟨a,r,A∪(a • integerBox 2 r),hN.trans hr0,Or.inr rfl,hDec,
      low_box_radius_charge hr1 hPaid,sourceRegularThrough_const_mono hReg hBD,hVertical⟩
  · have hR : 1≤R := hB1.trans hBR.le
    have hR2 : 2≤R := (Nat.le_trans (by decide : 2≤8) h8).trans hBR.le
    have h16 : 16≤B := Nat.le_trans (by decide : 16≤1000000) hBM
    have hCoefNat : 387072≤B^5 :=
      Nat.le_trans (by decide : 387072≤16^5) (Nat.pow_le_pow_left h16 5)
    have hCoef : (387072 : ℝ)≤(B : ℝ)^5 := by exact_mod_cast hCoefNat
    have hActualBad : 387072*(R : ℝ)^5<leftHorizontalEnergy (cutIndicator A) a R :=
      (mul_le_mul_of_nonneg_right hCoef (pow_nonneg (Nat.cast_nonneg _) _)).trans_lt hUp
    have hGain := box_remove_perimeter_decrease A a hR hActualBad
    have hDec : horizontalBoundaryCard (boxRemove A a R)<horizontalBoundaryCard A :=
      (Nat.le_add_right _ _).trans_lt hGain
    have hReg := sourceRegularThrough_dilate_twentyEight A hR2 hEndpoint
    have hRadius : 14*(R+1)≤28*R := high_box_regular_radius hR
    have hWhole : SourceRegularThrough A (regularBoxCoefficient B) (14*(R+1)) :=
      sourceRegularThrough_mono hReg hRadius
    refine ⟨a,R+1,boxRemove A a R,Nat.succ_le_succ (Nat.zero_le R),Or.inl rfl,
      hDec,high_box_radius_charge hR hB1 hGain,hWhole,?_⟩
    intro K
    have ht := cutVertical_remove_step_le A (a • integerBox 2 (R+1)) K
    have hb := translated_integerBox_vertical_perimeter_bound a
      (r := R+1) (Nat.succ_le_succ (Nat.zero_le R)) K
    exact ht.trans (add_le_add (le_refl _) hb)
  · obtain ⟨r,A',hr0,hr1,hMod,hDec,hPaid,hReg,hVertical⟩ :=
      exists_low_boundary_box_modification A a s ha has hB hBR.le hPrior hLow
    exact ⟨a,r,A',hN.trans hr0,hMod,hDec,low_box_radius_charge hr1 hPaid,
      sourceRegularThrough_const_mono hReg hBD,hVertical⟩

#print axioms regularBoxCoefficient_ge
#print axioms exists_regular_source_box_step
end
end RicciVerification.L1Perimeter
