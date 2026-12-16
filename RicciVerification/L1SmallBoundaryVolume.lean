module

public import RicciVerification.L1StrongRelativeIsoperimetry
public import RicciVerification.L1LowDensityGeometry
public import RicciVerification.L1RegularScaleExtension
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine small-side volume forced by a low actual source boundary.
The PROVED strong relative isoperimetric inequality is applied on the
actual radius floor(R/21) ball, and every edge is controlled inside the
original radiusR ball. Integer fifth powers preserve the critical B^6
volume/B^5 surface relation. No isoperimetry, volume or NY conclusion is
assumed; the resulting two true box-side alternatives are explicit. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev boundaryRelativeCoefficient : ℕ := 512*(1+120*ballRatioConstant)
abbrev boundaryVolumeFactor : ℕ := boundaryRelativeCoefficient^2
abbrev boundaryDensityThreshold : ℕ :=
  4*32768*16*2000^6*boundaryVolumeFactor+1000000+lowDensityThreshold

lemma boundaryVolumeFactor_pos : 0<boundaryVolumeFactor := by
  have h : 0<boundaryRelativeCoefficient := by unfold boundaryRelativeCoefficient;omega
  exact pow_pos h _

lemma boundaryDensityThreshold_ge_low : lowDensityThreshold ≤ boundaryDensityThreshold := by
  unfold boundaryDensityThreshold
  omega

/-- Actual low boundary in B(a,R) forces true small-side volume in the
sample ball, with the exact source-critical powers and one absolute factor. -/
theorem low_boundary_sample_volume (A : Finset (Point 2)) (a : Point 2) {B R : ℕ}
    (hR : 21 ≤ R)
    (hLow : (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R < (R : ℝ)^5) :
    B^6*min (localCutVolume A a (R/21)) (localOutsideVolume A a (R/21)) ≤
      boundaryVolumeFactor*R^6 := by
  let M := min (localCutVolume A a (R/21)) (localOutsideVolume A a (R/21))
  have hSample : 1 ≤ R/21 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.one_mul] using hR)
  have hIso := source_strong_relative_isoperimetry A a hSample
  have hCoeff : (boundaryRelativeCoefficient : ℝ)=512*(1+120*(ballRatioConstant : ℝ)) := by
    simp only [boundaryRelativeCoefficient,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  change (M : ℝ)^5 ≤ _ at hIso
  rw [←hCoeff] at hIso
  have hEMono := leftHorizontalEnergy_mono (cutIndicator A) a (Nat.mul_div_le R 21)
  have hE0 := leftHorizontalEnergy_nonneg (cutIndicator A) a R
  have hEs0 := leftHorizontalEnergy_nonneg (cutIndicator A) a (21*(R/21))
  have hIsoR : (M : ℝ)^5 ≤ ((boundaryRelativeCoefficient : ℝ)*leftHorizontalEnergy (cutIndicator A) a R)^6 := by
    calc
      _ ≤ ((boundaryRelativeCoefficient : ℝ)*leftHorizontalEnergy (cutIndicator A) a (21*(R/21)))^6 := hIso
      _ ≤ _ := by gcongr
  have hProd0 : 0 ≤ (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R := by positivity
  have hLow6 := pow_le_pow_left₀ hProd0 hLow.le 6
  have hCpos : 0<boundaryRelativeCoefficient := by unfold boundaryRelativeCoefficient;omega
  have hCPow : (boundaryRelativeCoefficient : ℝ)^6 ≤ (boundaryRelativeCoefficient : ℝ)^10 := by
    exact_mod_cast Nat.pow_le_pow_right hCpos (show 6 ≤ 10 by decide)
  have hDReal : (boundaryVolumeFactor : ℝ)=(boundaryRelativeCoefficient : ℝ)^2 := by
    simp only [boundaryVolumeFactor,Nat.cast_pow]
  have hVolPow : ((B : ℝ)^6*(M : ℝ))^5 ≤ ((boundaryVolumeFactor : ℝ)*(R : ℝ)^6)^5 := by
    rw [hDReal]
    calc
      ((B : ℝ)^6*(M : ℝ))^5=(B : ℝ)^30*(M : ℝ)^5 := by ring
      _ ≤ (B : ℝ)^30*((boundaryRelativeCoefficient : ℝ)*leftHorizontalEnergy (cutIndicator A) a R)^6 :=
        mul_le_mul_of_nonneg_left hIsoR (by positivity)
      _ = (boundaryRelativeCoefficient : ℝ)^6*((B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R)^6 := by ring
      _ ≤ (boundaryRelativeCoefficient : ℝ)^6*((R : ℝ)^5)^6 :=
        mul_le_mul_of_nonneg_left hLow6 (by positivity)
      _ ≤ (boundaryRelativeCoefficient : ℝ)^10*((R : ℝ)^5)^6 := mul_le_mul_of_nonneg_right hCPow (by positivity)
      _ = _ := by ring
  have hVol := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5 : ℕ)≠0 by decide)).mp hVolPow
  exact_mod_cast hVol

/-- The selected radius3N TRUE coordinate box is contained in the true
sample word ball, with no unstated comparison between their metrics. -/
theorem boundary_box_volume_le_sample (A : Finset (Point 2)) (a : Point 2) {R : ℕ}
    (hR : 1000 ≤ R) :
    boxCutVolume A a (3*lowDensityScale R) ≤ localCutVolume A a (R/21) ∧
      boxOutsideVolume A a (3*lowDensityScale R) ≤ localOutsideVolume A a (R/21) := by
  have hN : 1 ≤ lowDensityScale R := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.one_mul] using hR)
  have hNmul : 1000*lowDensityScale R ≤ R := Nat.mul_div_le R 1000
  have hRad : 14*(3*lowDensityScale R) ≤ R/21 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hOuter : a • integerBox 2 (3*lowDensityScale R) ⊆ leftWordBall a (R/21) := by
    have hb := (source_integer_box_geometry a (r := 3*lowDensityScale R) (by omega)).2.1
    intro x hx
    exact (mem_leftWordBall a x).mpr (wordBall_mono hRad ((mem_leftWordBall a x).mp (hb hx)))
  exact ⟨Finset.card_le_card (Finset.inter_subset_inter_left hOuter),
    Finset.card_le_card (Finset.sdiff_subset_sdiff_left A hOuter)⟩

/-- A TRUE low-boundary source ball has a TRUE small interior OR exterior
box-side volume at the actual modification scale. The side is selected
by actual finite cardinalities, not a regularity oracle. -/
theorem low_boundary_box_side_volume (A : Finset (Point 2)) (a : Point 2) {B R : ℕ}
    (hR : 1000 ≤ R)
    (hLow : (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R < (R : ℝ)^5) :
    (B^6*boxCutVolume A a (3*lowDensityScale R) ≤ boundaryVolumeFactor*R^6) ∨
    (B^6*boxOutsideVolume A a (3*lowDensityScale R) ≤ boundaryVolumeFactor*R^6) := by
  have hSmall := low_boundary_sample_volume A a (by omega) hLow
  have hVol := boundary_box_volume_le_sample A a hR
  rcases le_total (localCutVolume A a (R/21)) (localOutsideVolume A a (R/21)) with h | h
  · rw [Nat.min_eq_left h] at hSmall
    exact Or.inl ((Nat.mul_le_mul_left _ hVol.1).trans hSmall)
  · rw [Nat.min_eq_right h] at hSmall
    exact Or.inr ((Nat.mul_le_mul_left _ hVol.2).trans hSmall)

#print axioms low_boundary_sample_volume
#print axioms boundary_box_volume_le_sample
#print axioms low_boundary_box_side_volume

end
end RicciVerification.L1Perimeter
