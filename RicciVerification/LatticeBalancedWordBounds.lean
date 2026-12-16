module

public import RicciVerification.LatticeBalancedDirections
public import RicciVerification.L1SourceRunCharges
import Mathlib.Tactic.Ring

/-! Actual H5 balanced steps in every bounded integral projected direction
have source word length at most 26r for r>=1. The central correction,
all coordinate bounds and the horizontal word are proved. This uses the
owned square/remainder word construction and pinned Mathlib natAbs/sum
proofs, retaining original Apache2 attribution. No all-real-direction
measure, halfspace classification or corona theorem is assumed. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.Lattice
noncomputable section

 theorem balancedPairing_natAbs_le (u v : Fin 2 → ℤ) (r : ℕ)
    (hu : ∀j,(u j).natAbs≤r) (hv : ∀j,(v j).natAbs≤r) :
    (∑j,u j*v j).natAbs≤2*r^2 := by
  calc
    _ ≤ ∑j,(u j*v j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑_j : Fin 2,r*r := by
      apply Finset.sum_le_sum
      intro j _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hu j) (hv j)
    _ = _ := by simp;ring

 theorem balancedStep_coordinates_bound (u v : Fin 2 → ℤ) (r : ℕ)
    (hu : ∀j,(u j).natAbs≤r) (hv : ∀j,(v j).natAbs≤r) :
    (∀j,((balancedStep u v).x j).natAbs≤2*r) ∧
    (∀j,((balancedStep u v).y j).natAbs≤2*r) ∧
      (balancedStep u v).z.natAbs≤(2*r)^2 := by
  refine ⟨?_,?_,?_⟩
  · intro j
    change (2*1*u j).natAbs≤2*r
    simpa only [mul_one,Int.natAbs_mul,show (2 : ℤ).natAbs=2 by decide] using Nat.mul_le_mul_left 2 (hu j)
  · intro j
    change (2*1*v j).natAbs≤2*r
    simpa only [mul_one,Int.natAbs_mul,show (2 : ℤ).natAbs=2 by decide] using Nat.mul_le_mul_left 2 (hv j)
  · change (2*1*1*(∑j,u j*v j)).natAbs≤(2*r)^2
    simp only [mul_one,Int.natAbs_mul,show (2 : ℤ).natAbs=2 by decide]
    calc
      _ ≤ 2*(2*r^2) := Nat.mul_le_mul_left 2 (balancedPairing_natAbs_le u v r hu hv)
      _ = _ := by ring

 theorem balancedStep_mem_wordBall (u v : Fin 2 → ℤ) {r : ℕ} (hr : 1≤r)
    (hu : ∀j,(u j).natAbs≤r) (hv : ∀j,(v j).natAbs≤r) :
    balancedStep u v∈wordBall 2 (26*r) := by
  obtain ⟨hx,hy,hz⟩ := balancedStep_coordinates_bound u v r hu hv
  have h := coordinate_box_mem_wordBall (0 : Fin 2) (2*r) (balancedStep u v) hx hy hz
  exact wordBall_mono (by omega) h

 theorem balancedStep_boundary_le (A : Finset (Point 2)) (u v : Fin 2 → ℤ)
    {r : ℕ} (hr : 1≤r) (hu : ∀j,(u j).natAbs≤r) (hv : ∀j,(v j).natAbs≤r) :
    L1Perimeter.rightBoundaryCard A (balancedStep u v)≤26*r*L1Perimeter.horizontalBoundaryCard A := by
  exact L1Perimeter.rightBoundaryCard_wordBall_le A (balancedStep_mem_wordBall u v hr hu hv)

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.balancedPairing_natAbs_le
#print axioms RicciVerification.Lattice.balancedStep_coordinates_bound
#print axioms RicciVerification.Lattice.balancedStep_mem_wordBall
#print axioms RicciVerification.Lattice.balancedStep_boundary_le
