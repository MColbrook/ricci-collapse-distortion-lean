module

public import RicciVerification.L1WeightedDensityArithmetic
import Mathlib.Tactic.Linarith

/-! Genuine strict perimeter-decreasing source box modification for the
low-boundary failure case. The proved strong relative isoperimetric
estimate supplies an ACTUAL small interior or exterior box side; actual
coarea and captured old edges pay its crossing charge. No decrease,
volume alternative, or regularity conclusion is presumed in the final
theorem. Every true finite vertical truncation transfers. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

private lemma fourteen_box_radius_le {r N R : ℕ} (hN : 1≤N)
    (hNR : 1000*N≤R) (hr : r≤2*N) : 14*r≤R-1 := by omega


/-- A TRUE small interior box side and a TRUE central crossing edge yield a real box removal,
with strict integer perimeter decrease, a paid N^5 charge and every actual
finite-truncation vertical profile transferred. -/
theorem exists_weighted_inside_box_removal (A : Finset (Point 2)) (a : Point 2) (s : Letter 2) (ha : a ∈ A) (has : a*s.value ∉ A)
    {B R : ℕ} (hB : boundaryDensityThreshold ≤ B) (hBR : B ≤ R)
    (hReg : SourceRegularThrough A B (R-1))
    (hSmall : B^6*boxCutVolume A a (3*lowDensityScale R) ≤ boundaryVolumeFactor*R^6) :
    ∃ r : ℕ, lowDensityScale R ≤ r ∧ r ≤ 2*lowDensityScale R ∧
      horizontalBoundaryCard (A\(a • integerBox 2 r))<horizontalBoundaryCard A ∧
      (lowDensityScale R)^5 ≤ 65536*B^5*
        (horizontalBoundaryCard A-horizontalBoundaryCard (A\(a • integerBox 2 r))) ∧
      SourceRegularThrough A B (14*r) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (A\(a • integerBox 2 r)) K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5 := by
  have hBLow : lowDensityThreshold ≤ B := @Nat.le_trans lowDensityThreshold boundaryDensityThreshold B boundaryDensityThreshold_ge_low hB
  have hSc := lowDensity_scale_bounds hBLow hBR
  have hN : 1 ≤ lowDensityScale R := Nat.le_trans (by decide : 1≤1000) hSc.1
  have hRN := hSc.2.2.2.1
  obtain ⟨r,hr0,hr1,hCoarea⟩ := exists_box_low_interior_cross_radius A a hN
  have hCross : (B : ℝ)^6*(horizontalRegionCrossCard A (a • integerBox 2 r) : ℝ) ≤
      (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(lowDensityScale R : ℝ)^5 :=
    coarea_weighted_volume_scaled hN hRN hCoarea hSmall
  have hLower := lowDensity_captured_energy_lower A hBLow hBR hReg a s ha has
  have hEnergyOne := crossing_local_cut_energy_one_le A a s ha has (lowDensityInnerScale R)
  have hPath : a⁻¹*a ∈ wordBall 2 (smallBoundaryRadius B R) := by
    simpa only [inv_mul_cancel] using one_mem_wordBall 2 (smallBoundaryRadius B R)
  have hEnds := lowDensity_captured_box_endpoints A a a hBLow hBR hr0 hPath
  have hPer := volume_sensitive_remove_comparison A (a • integerBox 2 r)
    (leftWordBall a (lowDensityInnerScale R)) hEnds
  have hEnergy : finiteHorizontalCutEnergy A (leftWordBall a (lowDensityInnerScale R))=
      leftHorizontalEnergy (cutIndicator A) a (lowDensityInnerScale R) := by
    simp only [finiteHorizontalCutEnergy,leftHorizontalEnergy,Real.norm_eq_abs]
  rw [hEnergy] at hPer
  have hGain := weighted_density_perimeter_charge (B := B) (N := lowDensityScale R)
    (P := horizontalBoundaryCard A) (Q := horizontalBoundaryCard (A\(a • integerBox 2 r)))
    hB hEnergyOne (Nat.cast_nonneg _) hLower hCross hPer
  have hNmul : 1000*lowDensityScale R ≤ R := Nat.mul_div_le R 1000
  have hRegBox : SourceRegularThrough A B (14*r) := sourceRegularThrough_mono hReg (fourteen_box_radius_le hN hNmul hr1)
  refine ⟨r,hr0,hr1,hGain.1,hGain.2,hRegBox,?_⟩
  intro K
  have hp := cutVertical_remove_step_le A (a • integerBox 2 r) K
  have hb := translated_integerBox_vertical_perimeter_bound a (r := r) (hN.trans hr0) K
  exact hp.trans (add_le_add (le_refl _) hb)

/-- A TRUE small exterior box side and a TRUE central crossing edge yield a real box filling,
with strict integer perimeter decrease, a paid N^5 charge and every actual
finite-truncation vertical profile transferred. -/
theorem exists_weighted_outside_box_filling (A : Finset (Point 2)) (a : Point 2) (s : Letter 2) (ha : a ∈ A) (has : a*s.value ∉ A)
    {B R : ℕ} (hB : boundaryDensityThreshold ≤ B) (hBR : B ≤ R)
    (hReg : SourceRegularThrough A B (R-1))
    (hSmall : B^6*boxOutsideVolume A a (3*lowDensityScale R) ≤ boundaryVolumeFactor*R^6) :
    ∃ r : ℕ, lowDensityScale R ≤ r ∧ r ≤ 2*lowDensityScale R ∧
      horizontalBoundaryCard (A∪(a • integerBox 2 r))<horizontalBoundaryCard A ∧
      (lowDensityScale R)^5 ≤ 65536*B^5*
        (horizontalBoundaryCard A-horizontalBoundaryCard (A∪(a • integerBox 2 r))) ∧
      SourceRegularThrough A B (14*r) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (A∪(a • integerBox 2 r)) K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5 := by
  have hBLow : lowDensityThreshold ≤ B := @Nat.le_trans lowDensityThreshold boundaryDensityThreshold B boundaryDensityThreshold_ge_low hB
  have hSc := lowDensity_scale_bounds hBLow hBR
  have hN : 1 ≤ lowDensityScale R := Nat.le_trans (by decide : 1≤1000) hSc.1
  have hRN := hSc.2.2.2.1
  obtain ⟨r,hr0,hr1,hCoarea⟩ := exists_box_low_exterior_cross_radius A a hN
  have hCross : (B : ℝ)^6*(horizontalExteriorCrossCard A (a • integerBox 2 r) : ℝ) ≤
      (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(lowDensityScale R : ℝ)^5 :=
    coarea_weighted_volume_scaled hN hRN hCoarea hSmall
  have hLower := lowDensity_captured_energy_lower A hBLow hBR hReg a s ha has
  have hEnergyOne := crossing_local_cut_energy_one_le A a s ha has (lowDensityInnerScale R)
  have hPath : a⁻¹*a ∈ wordBall 2 (smallBoundaryRadius B R) := by
    simpa only [inv_mul_cancel] using one_mem_wordBall 2 (smallBoundaryRadius B R)
  have hEnds := lowDensity_captured_box_endpoints A a a hBLow hBR hr0 hPath
  have hPer := volume_sensitive_fill_comparison A (a • integerBox 2 r)
    (leftWordBall a (lowDensityInnerScale R)) hEnds
  have hEnergy : finiteHorizontalCutEnergy A (leftWordBall a (lowDensityInnerScale R))=
      leftHorizontalEnergy (cutIndicator A) a (lowDensityInnerScale R) := by
    simp only [finiteHorizontalCutEnergy,leftHorizontalEnergy,Real.norm_eq_abs]
  rw [hEnergy] at hPer
  have hGain := weighted_density_perimeter_charge (B := B) (N := lowDensityScale R)
    (P := horizontalBoundaryCard A) (Q := horizontalBoundaryCard (A∪(a • integerBox 2 r)))
    hB hEnergyOne (Nat.cast_nonneg _) hLower hCross hPer
  have hNmul : 1000*lowDensityScale R ≤ R := Nat.mul_div_le R 1000
  have hRegBox : SourceRegularThrough A B (14*r) := sourceRegularThrough_mono hReg (fourteen_box_radius_le hN hNmul hr1)
  refine ⟨r,hr0,hr1,hGain.1,hGain.2,hRegBox,?_⟩
  intro K
  have hp := cutVertical_fill_step_le A (a • integerBox 2 r) K
  have hb := translated_integerBox_vertical_perimeter_bound a (r := r) (hN.trans hr0) K
  exact hp.trans (add_le_add (le_refl _) hb)

/-- A genuine low-boundary failure at a genuine crossing edge gives an
actual removal OR filling with strict integer perimeter decrease. All
geometric and small-volume alternatives have been discharged. -/
theorem exists_low_boundary_box_modification (A : Finset (Point 2))
    (a : Point 2) (s : Letter 2) (ha : a ∈ A) (has : a*s.value ∉ A)
    {B R : ℕ} (hB : boundaryDensityThreshold ≤ B) (hBR : B ≤ R)
    (hReg : SourceRegularThrough A B (R-1))
    (hLow : (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R < (R : ℝ)^5) :
    ∃ (r : ℕ) (A' : Finset (Point 2)),
      lowDensityScale R ≤ r ∧ r ≤ 2*lowDensityScale R ∧
      (A'=A\(a • integerBox 2 r) ∨ A'=A∪(a • integerBox 2 r)) ∧
      horizontalBoundaryCard A'<horizontalBoundaryCard A ∧
      (lowDensityScale R)^5 ≤ 65536*B^5*(horizontalBoundaryCard A-horizontalBoundaryCard A') ∧
      SourceRegularThrough A B (14*r) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector A' K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5 := by
  have hLowB := @Nat.le_trans lowDensityThreshold boundaryDensityThreshold B boundaryDensityThreshold_ge_low hB
  have hMillion : 1000000 ≤ R := (lowDensityThreshold_ge_million.trans hLowB).trans hBR
  have hR : 1000 ≤ R := Nat.le_trans (by decide : 1000≤1000000) hMillion
  rcases low_boundary_box_side_volume A a hR hLow with hInside | hOutside
  · obtain ⟨r,hr0,hr1,hDec,hPaid,hRegBox,hVertical⟩ :=
      exists_weighted_inside_box_removal A a s ha has hB hBR hReg hInside
    exact ⟨r,A\(a • integerBox 2 r),hr0,hr1,Or.inl rfl,hDec,hPaid,hRegBox,hVertical⟩
  · obtain ⟨r,hr0,hr1,hDec,hPaid,hRegBox,hVertical⟩ :=
      exists_weighted_outside_box_filling A a s ha has hB hBR hReg hOutside
    exact ⟨r,A∪(a • integerBox 2 r),hr0,hr1,Or.inr rfl,hDec,hPaid,hRegBox,hVertical⟩

#print axioms exists_weighted_inside_box_removal
#print axioms exists_weighted_outside_box_filling
#print axioms exists_low_boundary_box_modification

end
end RicciVerification.L1Perimeter
