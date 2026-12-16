module

public import RicciVerification.L1LowDensityGeometry
public import RicciVerification.L1RegularScaleExtension
import Mathlib.Tactic.Linarith

/-! Genuine strict perimeter-decreasing source box modifications for BOTH
low-volume failure cases. Actual small-volume growth finds a nearby
crossing edge; actual prior regularity supplies captured old energy;
actual volume-sensitive coarea selects the box; exact scalar charges pay
the fifth-power radius budget. All finite vertical truncations transfer
through the TRUE localized profile. No decrease or regularity conclusion
is an input. Full corona/NY remains separate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- The actual low-interior-volume failure admits a real box removal,
with strict integer perimeter decrease, a paid N^5 charge and every actual
finite-truncation vertical profile transferred. -/
theorem exists_low_inside_box_removal (A : Finset (Point 2)) (a : Point 2) (ha : a ∈ A)
    {B R : ℕ} (hB : lowDensityThreshold ≤ B) (hBR : B ≤ R)
    (hReg : SourceRegularThrough A B (R-1))
    (hSmall : B^6*localCutVolume A a R<R^6) :
    ∃ r : ℕ, lowDensityScale R ≤ r ∧ r ≤ 2*lowDensityScale R ∧
      horizontalBoundaryCard (A\(a • integerBox 2 r))<horizontalBoundaryCard A ∧
      (lowDensityScale R)^5 ≤ 65536*B^5*
        (horizontalBoundaryCard A-horizontalBoundaryCard (A\(a • integerBox 2 r))) ∧
      SourceRegularThrough A B (14*r) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (A\(a • integerBox 2 r)) K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5 := by
  have hSc := lowDensity_scale_bounds hB hBR
  have hN : 1 ≤ lowDensityScale R := by have hh := hSc.1;omega
  have hRN := hSc.2.2.2.1
  obtain ⟨hTiny,y,s,hy,hys,hPath,hPathEnd⟩ := small_inside_has_close_boundary A a ha
    (lowDensityThreshold_ge_million.trans hB) hBR hSmall
  obtain ⟨r,hr0,hr1,hCoarea⟩ := exists_box_low_interior_cross_radius A a hN
  have hVol := (lowDensity_box_volume_le_word A a hB hBR).1
  have hBoxSmall : B^6*boxCutVolume A a (3*lowDensityScale R)<R^6 :=
    (Nat.mul_le_mul_left _ hVol).trans_lt hSmall
  have hCross : (B : ℝ)^6*(horizontalRegionCrossCard A (a • integerBox 2 r) : ℝ) ≤
      (16*2000^6 : ℝ)*(lowDensityScale R : ℝ)^5 :=
    coarea_small_volume_scaled hN hRN hCoarea hBoxSmall
  have hLower := lowDensity_captured_energy_lower A hB hBR hReg y s hy hys
  have hEnergyOne := crossing_local_cut_energy_one_le A y s hy hys (lowDensityInnerScale R)
  have hEnds := lowDensity_captured_box_endpoints A a y hB hBR hr0 hPath
  have hPer := volume_sensitive_remove_comparison A (a • integerBox 2 r)
    (leftWordBall y (lowDensityInnerScale R)) hEnds
  have hEnergy : finiteHorizontalCutEnergy A (leftWordBall y (lowDensityInnerScale R))=
      leftHorizontalEnergy (cutIndicator A) y (lowDensityInnerScale R) := by
    simp only [finiteHorizontalCutEnergy,leftHorizontalEnergy,Real.norm_eq_abs]
  rw [hEnergy] at hPer
  have hGain := low_density_perimeter_charge (B := B) (N := lowDensityScale R)
    (P := horizontalBoundaryCard A) (Q := horizontalBoundaryCard (A\(a • integerBox 2 r)))
    hB hEnergyOne (Nat.cast_nonneg _) hLower hCross hPer
  have hNmul : 1000*lowDensityScale R ≤ R := Nat.mul_div_le R 1000
  have hRegBox : SourceRegularThrough A B (14*r) := sourceRegularThrough_mono hReg (by omega)
  refine ⟨r,hr0,hr1,hGain.1,hGain.2,hRegBox,?_⟩
  intro K
  have hp := cutVertical_remove_step_le A (a • integerBox 2 r) K
  have hb := translated_integerBox_vertical_perimeter_bound a (r := r) (by omega) K
  exact hp.trans (add_le_add (le_refl _) hb)

/-- The actual low-exterior-volume failure admits a real box filling,
with strict integer perimeter decrease, a paid N^5 charge and every actual
finite-truncation vertical profile transferred. -/
theorem exists_low_outside_box_filling (A : Finset (Point 2)) (a : Point 2) (ha : a ∉ A)
    {B R : ℕ} (hB : lowDensityThreshold ≤ B) (hBR : B ≤ R)
    (hReg : SourceRegularThrough A B (R-1))
    (hSmall : B^6*localOutsideVolume A a R<R^6) :
    ∃ r : ℕ, lowDensityScale R ≤ r ∧ r ≤ 2*lowDensityScale R ∧
      horizontalBoundaryCard (A∪(a • integerBox 2 r))<horizontalBoundaryCard A ∧
      (lowDensityScale R)^5 ≤ 65536*B^5*
        (horizontalBoundaryCard A-horizontalBoundaryCard (A∪(a • integerBox 2 r))) ∧
      SourceRegularThrough A B (14*r) ∧
      ∀ K : ℕ, ‖cutVerticalVector A K‖ ≤ ‖cutVerticalVector (A∪(a • integerBox 2 r)) K‖+
        ‖localCutVerticalVector A (a • integerBox 2 r) K‖+486*(r : ℝ)^5 := by
  have hSc := lowDensity_scale_bounds hB hBR
  have hN : 1 ≤ lowDensityScale R := by have hh := hSc.1;omega
  have hRN := hSc.2.2.2.1
  obtain ⟨hTiny,y,s,hy,hys,hPath,hPathEnd⟩ := small_outside_has_close_boundary A a ha
    (lowDensityThreshold_ge_million.trans hB) hBR hSmall
  obtain ⟨r,hr0,hr1,hCoarea⟩ := exists_box_low_exterior_cross_radius A a hN
  have hVol := (lowDensity_box_volume_le_word A a hB hBR).2
  have hBoxSmall : B^6*boxOutsideVolume A a (3*lowDensityScale R)<R^6 :=
    (Nat.mul_le_mul_left _ hVol).trans_lt hSmall
  have hCross : (B : ℝ)^6*(horizontalExteriorCrossCard A (a • integerBox 2 r) : ℝ) ≤
      (16*2000^6 : ℝ)*(lowDensityScale R : ℝ)^5 :=
    coarea_small_volume_scaled hN hRN hCoarea hBoxSmall
  have hLower := lowDensity_captured_energy_lower A hB hBR hReg y s hy hys
  have hEnergyOne := crossing_local_cut_energy_one_le A y s hy hys (lowDensityInnerScale R)
  have hEnds := lowDensity_captured_box_endpoints A a y hB hBR hr0 hPath
  have hPer := volume_sensitive_fill_comparison A (a • integerBox 2 r)
    (leftWordBall y (lowDensityInnerScale R)) hEnds
  have hEnergy : finiteHorizontalCutEnergy A (leftWordBall y (lowDensityInnerScale R))=
      leftHorizontalEnergy (cutIndicator A) y (lowDensityInnerScale R) := by
    simp only [finiteHorizontalCutEnergy,leftHorizontalEnergy,Real.norm_eq_abs]
  rw [hEnergy] at hPer
  have hGain := low_density_perimeter_charge (B := B) (N := lowDensityScale R)
    (P := horizontalBoundaryCard A) (Q := horizontalBoundaryCard (A∪(a • integerBox 2 r)))
    hB hEnergyOne (Nat.cast_nonneg _) hLower hCross hPer
  have hNmul : 1000*lowDensityScale R ≤ R := Nat.mul_div_le R 1000
  have hRegBox : SourceRegularThrough A B (14*r) := sourceRegularThrough_mono hReg (by omega)
  refine ⟨r,hr0,hr1,hGain.1,hGain.2,hRegBox,?_⟩
  intro K
  have hp := cutVertical_fill_step_le A (a • integerBox 2 r) K
  have hb := translated_integerBox_vertical_perimeter_bound a (r := r) (by omega) K
  exact hp.trans (add_le_add (le_refl _) hb)

#print axioms exists_low_inside_box_removal
#print axioms exists_low_outside_box_filling

end
end RicciVerification.L1Perimeter
