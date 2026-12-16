module

public import RicciVerification.L1LowDensityArithmetic
public import RicciVerification.L1SmallVolumeBoundary
public import RicciVerification.L1BoxGoodRadius
public import RicciVerification.L1CutCapturedEnergy
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine geometry for the low-volume source bad-scale cases. Exact
integer floors give an actual inner word ball and actual enclosing box;
true source box reachability bounds its cut/exterior volume by the real
original ball volume. Actual prior regularity supplies captured energy.
None of the geometric or radius conclusions is an assumption. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev lowDensityScale (R : ℕ) : ℕ := R/1000
abbrev lowDensityInnerScale (R : ℕ) : ℕ := lowDensityScale R/4

theorem lowDensity_scale_bounds {B R : ℕ} (hB : lowDensityThreshold ≤ B) (hBR : B ≤ R) :
    1000 ≤ lowDensityScale R ∧ 1 ≤ lowDensityInnerScale R ∧
      lowDensityScale R ≤ 8*lowDensityInnerScale R ∧ R ≤ 2000*lowDensityScale R ∧
      42*lowDensityScale R ≤ R ∧ 2*lowDensityScale R ≤ R-1 ∧
      smallBoundaryRadius B R ≤ lowDensityInnerScale R ∧
      2*lowDensityInnerScale R+1 ≤ lowDensityScale R := by
  have hMillion : 1000000 ≤ R := (lowDensityThreshold_ge_million.trans hB).trans hBR
  have hN : 1000 ≤ lowDensityScale R := (Nat.le_div_iff_mul_le (by decide)).mpr (by norm_num;exact hMillion)
  have hFloor : R < 1000*(lowDensityScale R+1) := Nat.lt_mul_div_succ R (by decide)
  have hNmul : 1000*lowDensityScale R ≤ R := Nat.mul_div_le R 1000
  have hQ : 1 ≤ lowDensityInnerScale R := by unfold lowDensityInnerScale;omega
  have hNQ : lowDensityScale R ≤ 8*lowDensityInnerScale R := by unfold lowDensityInnerScale;omega
  have hRho : smallBoundaryRadius B R ≤ lowDensityInnerScale R :=
    smallBoundaryRadius_le_quarter (lowDensityThreshold_ge_million.trans hB) hBR
  refine ⟨hN,hQ,hNQ,by omega,by omega,by omega,hRho,?_⟩
  unfold lowDensityInnerScale
  omega

/-- Actual radius3N coordinate-box volumes are bounded by the actual
original radiusR word-ball volumes, for BOTH true cut sides. -/
theorem lowDensity_box_volume_le_word (A : Finset (Point 2)) (a : Point 2) {B R : ℕ}
    (hB : lowDensityThreshold ≤ B) (hBR : B ≤ R) :
    boxCutVolume A a (3*lowDensityScale R) ≤ localCutVolume A a R ∧
      boxOutsideVolume A a (3*lowDensityScale R) ≤ localOutsideVolume A a R := by
  have hSc := lowDensity_scale_bounds hB hBR
  have hN := hSc.1
  have h42 := hSc.2.2.2.2.1
  have hOuter : a • integerBox 2 (3*lowDensityScale R) ⊆ leftWordBall a R := by
    have hb := (source_integer_box_geometry a (r := 3*lowDensityScale R) (by omega)).2.1
    intro x hx
    exact (mem_leftWordBall a x).mpr (wordBall_mono (by omega)
      ((mem_leftWordBall a x).mp (hb hx)))
  constructor
  · exact Finset.card_le_card (Finset.inter_subset_inter_left hOuter)
  · exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left A hOuter)

/-- Genuine previous-scale surface regularity supplies the captured old
energy with the explicit exact radius-loss coefficient8^5=32768. -/
theorem lowDensity_captured_energy_lower (A : Finset (Point 2)) {B R : ℕ}
    (hB : lowDensityThreshold ≤ B) (hBR : B ≤ R) (hReg : SourceRegularThrough A B (R-1))
    (y : Point 2) (s : Letter 2) (hy : y ∈ A) (hys : y*s.value ∉ A) :
    (lowDensityScale R : ℝ)^5 ≤ 32768*(B : ℝ)^5*
      leftHorizontalEnergy (cutIndicator A) y (lowDensityInnerScale R) := by
  have hSc := lowDensity_scale_bounds hB hBR
  have hQ := hSc.2.1
  have hNQ := hSc.2.2.1
  have hNPrev := hSc.2.2.2.2.2.1
  have hQPrev : lowDensityInnerScale R ≤ R-1 := by
    have hQN : lowDensityInnerScale R ≤ lowDensityScale R := Nat.div_le_self _ _
    omega
  have hLow := hReg.2.2.2 y s hy hys (lowDensityInnerScale R) hQ hQPrev
  have hNQReal : (lowDensityScale R : ℝ) ≤ 8*(lowDensityInnerScale R : ℝ) := by exact_mod_cast hNQ
  calc
    _ ≤ (8*(lowDensityInnerScale R : ℝ))^5 := by gcongr
    _ = 32768*(lowDensityInnerScale R : ℝ)^5 := by ring
    _ ≤ 32768*((B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) y (lowDensityInnerScale R)) :=
      mul_le_mul_of_nonneg_left hLow (by norm_num)
    _ = _ := by ring

/-- The actual nearby crossing edge and actual scale choices discharge
BOTH endpoint containment constraints for every selected good box. -/
theorem lowDensity_captured_box_endpoints (A : Finset (Point 2)) (a y : Point 2) {B R r : ℕ}
    (hB : lowDensityThreshold ≤ B) (hBR : B ≤ R) (hr : lowDensityScale R ≤ r)
    (hPath : a⁻¹*y ∈ wordBall 2 (smallBoundaryRadius B R)) :
    ∀ x ∈ leftWordBall y (lowDensityInnerScale R), ∀ s : Letter 2,
      x ∈ a • integerBox 2 r ∧ x*s.value ∈ a • integerBox 2 r := by
  have hSc := lowDensity_scale_bounds hB hBR
  have hRho := hSc.2.2.2.2.2.2.1
  have hIn := hSc.2.2.2.2.2.2.2
  apply box_captured_edge_endpoints a y hPath
  omega

#print axioms lowDensity_scale_bounds
#print axioms lowDensity_box_volume_le_word
#print axioms lowDensity_captured_energy_lower
#print axioms lowDensity_captured_box_endpoints

end
end RicciVerification.L1Perimeter
