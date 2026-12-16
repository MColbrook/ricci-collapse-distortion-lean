module

public import RicciVerification.L1NearbyBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine quantitative nearby boundaries for the small-volume failure
cases. Actual source R^6 ball growth discharges the pigeonhole count and
exact natural division constructs a radius far below R/1000. No boundary
witness, volume growth or scale comparison is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev smallBoundaryRadius (B R : ℕ) : ℕ := 64*(R/B+1)

/-- True source ball growth dominates every genuinely small volume,
using an explicitly constructed natural radius, without numerical roots. -/
theorem small_volume_lt_boundary_ball {B R V : ℕ} (hB : 0<B) (hSmall : B^6*V<R^6) :
    V < wordBallCard 2 (smallBoundaryRadius B R) := by
  have hQuot : R ≤ B*(R/B+1) := (Nat.lt_mul_div_succ R hB).le
  have hRho : 64*R ≤ B*smallBoundaryRadius B R := by
    have h := Nat.mul_le_mul_left 64 hQuot
    simpa only [smallBoundaryRadius,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have hCoeff : (2*32^6)*R^6 ≤ B^6*(smallBoundaryRadius B R)^6 := by
    calc
      _ ≤ 64^6*R^6 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (64*R)^6 := by ring
      _ ≤ (B*smallBoundaryRadius B R)^6 := Nat.pow_le_pow_left hRho 6
      _ = _ := by ring
  have hWord := wordBallCard_lower_power (m := 2) (by decide) (by decide) (smallBoundaryRadius B R)
  norm_num at hWord
  by_contra hn
  have hCount : wordBallCard 2 (smallBoundaryRadius B R) ≤ V := by omega
  have hVol : (smallBoundaryRadius B R)^6 ≤ (2*32^6)*V :=
    hWord.trans (Nat.mul_le_mul_left _ hCount)
  have hBound : (2*32^6)*R^6 ≤ (2*32^6)*(B^6*V) := by
    calc
      _ ≤ B^6*(smallBoundaryRadius B R)^6 := hCoeff
      _ ≤ B^6*((2*32^6)*V) := Nat.mul_le_mul_left _ hVol
      _ = _ := by ring
  have hStrict : (2*32^6)*(B^6*V)<(2*32^6)*R^6 := Nat.mul_lt_mul_of_pos_left hSmall (by norm_num)
  exact Nat.lt_irrefl _ (hBound.trans_lt hStrict)

lemma smallBoundaryRadius_scaled_le {B R K : ℕ} (hB : 0<B) (hBR : B ≤ R) (hKB : 128*K ≤ B) :
    K*smallBoundaryRadius B R ≤ R := by
  have hq : 1 ≤ R/B := (Nat.le_div_iff_mul_le hB).mpr (by simpa only [Nat.one_mul] using hBR)
  have hRho : smallBoundaryRadius B R ≤ 128*(R/B) := by unfold smallBoundaryRadius;omega
  calc
    _ ≤ K*(128*(R/B)) := Nat.mul_le_mul_left K hRho
    _ = (128*K)*(R/B) := by ring
    _ ≤ B*(R/B) := Nat.mul_le_mul_right _ hKB
    _ ≤ R := Nat.mul_div_le R B

/-- One fixed large regularity parameter makes the actual nearby radius
at most a quarter of the actual floor(R/1000) modification scale. -/
theorem smallBoundaryRadius_le_quarter {B R : ℕ} (hB : 1000000 ≤ B) (hBR : B ≤ R) :
    smallBoundaryRadius B R ≤ (R/1000)/4 := by
  have hScaled := smallBoundaryRadius_scaled_le (K := 4000) (show 0<B by omega) hBR (show 128*4000 ≤ B by omega)
  have hDiv : smallBoundaryRadius B R ≤ R/4000 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa only [Nat.mul_comm] using hScaled)
  rw [Nat.div_div_eq_div_mul]
  norm_num only [show 1000*4=4000 by decide]
  exact hDiv

/-- Actual low interior volume produces an ACTUAL source boundary edge
within the explicitly controlled tiny radius, with both endpoints. -/
theorem small_inside_has_close_boundary (A : Finset (Point 2)) (a : Point 2) (ha : a ∈ A)
    {B R : ℕ} (hB : 1000000 ≤ B) (hBR : B ≤ R)
    (hSmall : B^6*localCutVolume A a R<R^6) :
    smallBoundaryRadius B R ≤ (R/1000)/4 ∧
      ∃ (y : Point 2) (s : Letter 2), y ∈ A ∧ y*s.value ∉ A ∧
        a⁻¹*y ∈ wordBall 2 (smallBoundaryRadius B R) ∧
        a⁻¹*(y*s.value) ∈ wordBall 2 (smallBoundaryRadius B R) := by
  have hQuarter := smallBoundaryRadius_le_quarter hB hBR
  have hRhoR : smallBoundaryRadius B R ≤ R := hQuarter.trans
    ((Nat.div_le_self (R/1000) 4).trans (Nat.div_le_self R 1000))
  exact ⟨hQuarter,exists_nearby_boundary_of_small_inside A a ha hRhoR
    (small_volume_lt_boundary_ball (by omega) hSmall)⟩

/-- Actual low exterior volume produces the same genuine CUT-to-
EXTERIOR edge orientation, with no finite-complement assumption. -/
theorem small_outside_has_close_boundary (A : Finset (Point 2)) (a : Point 2) (ha : a ∉ A)
    {B R : ℕ} (hB : 1000000 ≤ B) (hBR : B ≤ R)
    (hSmall : B^6*localOutsideVolume A a R<R^6) :
    smallBoundaryRadius B R ≤ (R/1000)/4 ∧
      ∃ (y : Point 2) (s : Letter 2), y ∈ A ∧ y*s.value ∉ A ∧
        a⁻¹*y ∈ wordBall 2 (smallBoundaryRadius B R) ∧
        a⁻¹*(y*s.value) ∈ wordBall 2 (smallBoundaryRadius B R) := by
  have hQuarter := smallBoundaryRadius_le_quarter hB hBR
  have hRhoR : smallBoundaryRadius B R ≤ R := hQuarter.trans
    ((Nat.div_le_self (R/1000) 4).trans (Nat.div_le_self R 1000))
  exact ⟨hQuarter,exists_nearby_boundary_of_small_outside A a ha hRhoR
    (small_volume_lt_boundary_ball (by omega) hSmall)⟩

#print axioms small_volume_lt_boundary_ball
#print axioms smallBoundaryRadius_le_quarter
#print axioms small_inside_has_close_boundary
#print axioms small_outside_has_close_boundary

end
end RicciVerification.L1Perimeter
