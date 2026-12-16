module

public import RicciVerification.L1MinimizerExteriorVolume
public import RicciVerification.L1MinimizerDensity
public import RicciVerification.L1GlobalIsoperimetry
public import RicciVerification.L1DiscreteDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine exterior volume density for actual finite-region minimizing
source H5 cuts. Every set used in global isoperimetry is the finite ball
minus A; the infinite complement is never passed to a finite-cut theorem.
Actual filling competitors and integer ODE growth discharge the density
bound. The final theorem constructs one actual minimizer with both sides'
true sixth-power volume density at their respective centers. -/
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
theorem minimizing_cut_exterior_volume_recurrence (A S : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a (r+1) ⊆ S) :
    (localOutsideVolume A a (r+1))^5 ≤
      295147905179352825856*(localOutsideVolume A a (r+2)-localOutsideVolume A a r)^6 := by
  have hp := minimizing_cut_ball_exterior_perimeter_le A S a r hmin hBall
  have hi := source_hfive_global_isoperimetry (leftWordBall a (r+1)\A)
  calc
    _ ≤ 17592186044416*(horizontalBoundaryCard (leftWordBall a (r+1)\A))^6 := hi
    _ ≤ 17592186044416*(16*(localOutsideVolume A a (r+2)-localOutsideVolume A a r))^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 6)
    _ = _ := by ring

lemma localOutsideVolume_zero_pos (A : Finset (Point 2)) {a : Point 2} (ha : a ∉ A) :
    1 ≤ localOutsideVolume A a 0 := by
  apply Finset.card_pos.mpr
  refine ⟨a,Finset.mem_sdiff.mpr ⟨?_,ha⟩⟩
  apply (mem_leftWordBall a a).mpr
  simpa only [inv_mul_cancel] using one_mem_wordBall 2 0

/-- Genuine exterior volume density at every even radius of any actual
finite-region perimeter minimizer, centered at any point outside the cut. -/
theorem minimizing_cut_exterior_density_even (A S : Finset (Point 2)) {a : Point 2}
    (ha : a ∉ A) (N : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a (2*N) ⊆ S) :
    (N+1)^6 ≤ 262144^6*localOutsideVolume A a (2*N) := by
  let w (n : ℕ) := localOutsideVolume A a (2*n)
  have hStart : 1 ≤ w 0 := by simpa only [w,Nat.mul_zero] using localOutsideVolume_zero_pos A ha
  have hMono (n : ℕ) (hn : n<N) : w n ≤ w (n+1) :=
    localOutsideVolume_monotone A a (by omega)
  have hRec (n : ℕ) (hn : n<N) :
      (w n)^5 ≤ 295147905179352825856*(w (n+1)-w n)^6 := by
    have hSub : leftWordBall a (2*n+1) ⊆ S := by
      intro x hx
      exact hBall ((mem_leftWordBall a x).mpr
        (wordBall_mono (by omega) ((mem_leftWordBall a x).mp hx)))
    have hp := minimizing_cut_exterior_volume_recurrence A S a (2*n) hmin hSub
    have hv : (localOutsideVolume A a (2*n))^5 ≤ (localOutsideVolume A a (2*n+1))^5 :=
      Nat.pow_le_pow_left (localOutsideVolume_monotone A a (by omega)) 5
    simpa only [w,show 2*(n+1)=2*n+2 by omega] using hv.trans hp
  exact discrete_sixth_power_growth w (by norm_num) (by norm_num) hStart hMono hRec

/-- Actual one-sided source H5 density, at every integer radius,
including radius zero. The sole geometric condition is that the entire
ball is inside the actual finite modification region. -/
theorem minimizing_cut_exterior_density (A S : Finset (Point 2)) {a : Point 2}
    (ha : a ∉ A) (R : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a R ⊆ S) :
    R^6 ≤ 524288^6*localOutsideVolume A a R := by
  let N := R/2
  have hR : R ≤ 2*(N+1) := by dsimp [N];omega
  have hNR : 2*N ≤ R := by dsimp [N];omega
  have hSub : leftWordBall a (2*N) ⊆ S := by
    intro x hx
    exact hBall ((mem_leftWordBall a x).mpr (wordBall_mono hNR ((mem_leftWordBall a x).mp hx)))
  have hd := minimizing_cut_exterior_density_even A S ha N hmin hSub
  have hvol := localOutsideVolume_monotone A a hNR
  calc
    R^6 ≤ (2*(N+1))^6 := Nat.pow_le_pow_left hR 6
    _ = 64*(N+1)^6 := by ring
    _ ≤ 64*(262144^6*localOutsideVolume A a (2*N)) := Nat.mul_le_mul_left _ hd
    _ ≤ 64*(262144^6*localOutsideVolume A a R) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hvol)
    _ = _ := by ring

/-- An actual constructed finite-region minimizer has genuine exterior
density at every center outside the cut and every ball lying in the region. -/
theorem exists_minimizing_modification_with_exterior_density (A S : Finset (Point 2)) :
    ∃ B : Finset (Point 2), A ∆ B ⊆ S ∧ horizontalBoundaryCard B ≤ horizontalBoundaryCard A ∧
      (∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard B ≤ horizontalBoundaryCard C) ∧
      ∀ a ∉ B, ∀ R : ℕ, leftWordBall a R ⊆ S →
        R^6 ≤ 524288^6*localOutsideVolume B a R := by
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
  exact minimizing_cut_exterior_density B S ha R hminB hBall

/-- One actual finite-region minimizing modification has both genuine
sides' volume density, at every center belonging to the respective side. -/
theorem exists_minimizing_modification_with_two_sided_density (A S : Finset (Point 2)) :
    ∃ B : Finset (Point 2), A ∆ B ⊆ S ∧ horizontalBoundaryCard B ≤ horizontalBoundaryCard A ∧
      (∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard B ≤ horizontalBoundaryCard C) ∧
      ∀ a : Point 2, ∀ R : ℕ, leftWordBall a R ⊆ S →
        (a ∈ B → R^6 ≤ 524288^6*localCutVolume B a R) ∧
        (a ∉ B → R^6 ≤ 524288^6*localOutsideVolume B a R) := by
  obtain ⟨B,hmod,hBA,hmin,hInside⟩ := exists_minimizing_modification_with_interior_density A S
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
  intro a R hBall
  exact ⟨fun ha => hInside a ha R hBall,
    fun ha => minimizing_cut_exterior_density B S ha R hminB hBall⟩

#print axioms minimizing_cut_exterior_volume_recurrence
#print axioms minimizing_cut_exterior_density_even
#print axioms minimizing_cut_exterior_density
#print axioms exists_minimizing_modification_with_exterior_density
#print axioms exists_minimizing_modification_with_two_sided_density

end
end RicciVerification.L1Perimeter
