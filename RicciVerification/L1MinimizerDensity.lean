module

public import RicciVerification.L1MinimizerVolume
public import RicciVerification.L1GlobalIsoperimetry
public import RicciVerification.L1DiscreteDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine one-sided volume density for actual finite-region minimizing
source H5 cuts. Actual volume-sensitive truncation, actual global
isoperimetry and integer ODE growth discharge every density estimate.
The final existence theorem constructs the minimizing cut; neither
minimality nor a density conclusion is assumed there. Exterior density,
corona geometry and NY remain separate obligations. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Actual minimizing cut volumes satisfy a genuine sixth-power
recurrence, with the exact explicit constant 2^68. -/
theorem minimizing_cut_volume_recurrence (A S : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a (r+1) ⊆ S) :
    (localCutVolume A a (r+1))^5 ≤
      295147905179352825856*(localCutVolume A a (r+2)-localCutVolume A a r)^6 := by
  have hp := minimizing_cut_ball_perimeter_le A S a r hmin hBall
  have hi := source_hfive_global_isoperimetry (A∩leftWordBall a (r+1))
  calc
    _ ≤ 17592186044416*(horizontalBoundaryCard (A∩leftWordBall a (r+1)))^6 := hi
    _ ≤ 17592186044416*(16*(localCutVolume A a (r+2)-localCutVolume A a r))^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 6)
    _ = _ := by ring

lemma localCutVolume_zero_pos (A : Finset (Point 2)) {a : Point 2} (ha : a ∈ A) :
    1 ≤ localCutVolume A a 0 := by
  apply Finset.card_pos.mpr
  refine ⟨a,Finset.mem_inter.mpr ⟨ha,?_⟩⟩
  apply (mem_leftWordBall a a).mpr
  simpa only [inv_mul_cancel] using one_mem_wordBall 2 0

/-- Genuine interior volume density at every even radius of any actual
finite-region perimeter minimizer, centered at any of its cut points. -/
theorem minimizing_cut_interior_density_even (A S : Finset (Point 2)) {a : Point 2}
    (ha : a ∈ A) (N : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a (2*N) ⊆ S) :
    (N+1)^6 ≤ 262144^6*localCutVolume A a (2*N) := by
  let w (n : ℕ) := localCutVolume A a (2*n)
  have hStart : 1 ≤ w 0 := by simpa only [w,Nat.mul_zero] using localCutVolume_zero_pos A ha
  have hMono (n : ℕ) (hn : n<N) : w n ≤ w (n+1) :=
    localCutVolume_monotone A a (by omega)
  have hRec (n : ℕ) (hn : n<N) :
      (w n)^5 ≤ 295147905179352825856*(w (n+1)-w n)^6 := by
    have hSub : leftWordBall a (2*n+1) ⊆ S := by
      intro x hx
      exact hBall ((mem_leftWordBall a x).mpr
        (wordBall_mono (by omega) ((mem_leftWordBall a x).mp hx)))
    have hp := minimizing_cut_volume_recurrence A S a (2*n) hmin hSub
    have hv : (localCutVolume A a (2*n))^5 ≤ (localCutVolume A a (2*n+1))^5 :=
      Nat.pow_le_pow_left (localCutVolume_monotone A a (by omega)) 5
    simpa only [w,show 2*(n+1)=2*n+2 by omega] using hv.trans hp
  exact discrete_sixth_power_growth w (by norm_num) (by norm_num) hStart hMono hRec

/-- Actual one-sided source H5 density, at every integer radius,
including radius zero. The sole geometric condition is that the entire
ball is inside the actual finite modification region. -/
theorem minimizing_cut_interior_density (A S : Finset (Point 2)) {a : Point 2}
    (ha : a ∈ A) (R : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a R ⊆ S) :
    R^6 ≤ 524288^6*localCutVolume A a R := by
  let N := R/2
  have hR : R ≤ 2*(N+1) := by dsimp [N];omega
  have hNR : 2*N ≤ R := by dsimp [N];omega
  have hSub : leftWordBall a (2*N) ⊆ S := by
    intro x hx
    exact hBall ((mem_leftWordBall a x).mpr (wordBall_mono hNR ((mem_leftWordBall a x).mp hx)))
  have hd := minimizing_cut_interior_density_even A S ha N hmin hSub
  have hvol := localCutVolume_monotone A a hNR
  calc
    R^6 ≤ (2*(N+1))^6 := Nat.pow_le_pow_left hR 6
    _ = 64*(N+1)^6 := by ring
    _ ≤ 64*(262144^6*localCutVolume A a (2*N)) := Nat.mul_le_mul_left _ hd
    _ ≤ 64*(262144^6*localCutVolume A a R) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hvol)
    _ = _ := by ring

/-- An actual constructed finite-region minimizer has genuine interior
density at every center in the cut and every ball lying in the region. -/
theorem exists_minimizing_modification_with_interior_density (A S : Finset (Point 2)) :
    ∃ B : Finset (Point 2), A ∆ B ⊆ S ∧ horizontalBoundaryCard B ≤ horizontalBoundaryCard A ∧
      (∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard B ≤ horizontalBoundaryCard C) ∧
      ∀ a ∈ B, ∀ R : ℕ, leftWordBall a R ⊆ S →
        R^6 ≤ 524288^6*localCutVolume B a R := by
  obtain ⟨B,hmod,hBA,hmin⟩ := exists_perimeter_minimizing_modification A S
  refine ⟨B,hmod,hBA,hmin,?_⟩
  have hminB : ∀ C : Finset (Point 2), B ∆ C ⊆ S → horizontalBoundaryCard B ≤ horizontalBoundaryCard C := by
    intro C hC
    apply hmin C
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ha | hc
    · by_cases hxB : x ∈ B
      · exact hC (Finset.mem_symmDiff.mpr (Or.inl ⟨hxB,ha.2⟩))
      · exact hmod (Finset.mem_symmDiff.mpr (Or.inl ⟨ha.1,hxB⟩))
    · by_cases hxB : x ∈ B
      · exact hmod (Finset.mem_symmDiff.mpr (Or.inr ⟨hxB,hc.2⟩))
      · exact hC (Finset.mem_symmDiff.mpr (Or.inr ⟨hc.1,hxB⟩))
  intro a ha R hBall
  exact minimizing_cut_interior_density B S ha R hminB hBall

#print axioms minimizing_cut_volume_recurrence
#print axioms minimizing_cut_interior_density_even
#print axioms minimizing_cut_interior_density
#print axioms exists_minimizing_modification_with_interior_density

end
end RicciVerification.L1Perimeter
