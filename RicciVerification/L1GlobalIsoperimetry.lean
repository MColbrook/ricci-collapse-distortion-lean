module

public import RicciVerification.L1GlobalCutCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine global homogeneous isoperimetry for EVERY finite source H5
cut. Finite overlap counting and the proved actual R^6 ball growth give
|A|^5 <= 2^44 P(A)^6. The proof chooses an actual least integer radius;
there is no isoperimetric, expansion or perimeter-growth hypothesis.
This supports density regularization, not the NY square function. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Genuine global isoperimetry on the actual source integer H5 group,
with an explicit absolute constant and all finite cuts, including empty. -/
theorem source_hfive_global_isoperimetry (A : Finset (Point 2)) :
    A.card^5 ≤ 17592186044416*(horizontalBoundaryCard A)^6 := by
  by_cases hA : A.card=0
  · simp [hA]
  have hApos : 0<A.card := Nat.pos_of_ne_zero hA
  have hPpos : 0<horizontalBoundaryCard A := horizontalBoundaryCard_pos (by decide)
    A (Finset.card_pos.mp hApos)
  have hex : ∃ r : ℕ, 1 ≤ r ∧ 2*A.card ≤ wordBallCard 2 r := by
    let n := 4294967296*A.card+1
    have hn1 : 1 ≤ n := by dsimp [n];omega
    have hnPow : n ≤ n^6 := le_self_pow₀ hn1 (by decide)
    have hl := wordBallCard_lower_power (m := 2) (by decide) (by decide) n
    norm_num at hl
    refine ⟨n,hn1,?_⟩
    have hlin : 4294967296*A.card+1 ≤ 2147483648*wordBallCard 2 n := by
      change n ≤ _
      exact hnPow.trans hl
    nlinarith only [hlin]
  let R := Nat.find hex
  have hR : 1 ≤ R := (Nat.find_spec hex).1
  have hbig : 2*A.card ≤ wordBallCard 2 R := (Nat.find_spec hex).2
  have hCard := cut_card_le_radius_perimeter A hbig
  by_cases hRone : R=1
  · have hAP : A.card ≤ 2*horizontalBoundaryCard A := by simpa only [hRone,Nat.mul_one] using hCard
    have hPow := Nat.pow_le_pow_left hAP 5
    have hP56 : (horizontalBoundaryCard A)^5 ≤ (horizontalBoundaryCard A)^6 :=
      Nat.pow_le_pow_right hPpos (by decide)
    calc
      A.card^5 ≤ (2*horizontalBoundaryCard A)^5 := hPow
      _ = 32*(horizontalBoundaryCard A)^5 := by ring
      _ ≤ 32*(horizontalBoundaryCard A)^6 := Nat.mul_le_mul_left _ hP56
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  · have hRtwo : 2 ≤ R := by omega
    have hsmall : wordBallCard 2 (R-1) < 2*A.card := by
      by_contra hn
      have hbad : 1 ≤ R-1 ∧ 2*A.card ≤ wordBallCard 2 (R-1) := ⟨by omega,by omega⟩
      have hmin : R ≤ R-1 := Nat.find_min' hex hbad
      omega
    have hl := wordBallCard_lower_power (m := 2) (by decide) (by decide) (R-1)
    norm_num at hl
    have hvol : (R-1)^6 ≤ 4294967296*A.card := by nlinarith
    have hRle : R ≤ 2*(R-1) := by omega
    have hAR : A.card ≤ 4*(R-1)*horizontalBoundaryCard A := by
      nlinarith [Nat.mul_le_mul_right (horizontalBoundaryCard A) hRle]
    have hProd : A.card^6 ≤ 17592186044416*A.card*(horizontalBoundaryCard A)^6 := by
      calc
        A.card^6 ≤ (4*(R-1)*horizontalBoundaryCard A)^6 := Nat.pow_le_pow_left hAR _
        _ = 4096*(R-1)^6*(horizontalBoundaryCard A)^6 := by ring
        _ ≤ 4096*(4294967296*A.card)*(horizontalBoundaryCard A)^6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvol)
        _ = _ := by ring
    apply le_of_mul_le_mul_left (a := A.card) _ hApos
    calc
      A.card*A.card^5=A.card^6 := by ring
      _ ≤ 17592186044416*A.card*(horizontalBoundaryCard A)^6 := hProd
      _ = _ := by ring

#print axioms source_hfive_global_isoperimetry

end
end RicciVerification.L1Perimeter
