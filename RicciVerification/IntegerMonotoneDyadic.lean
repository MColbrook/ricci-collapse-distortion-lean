module

public import RicciVerification.IntegerMonotoneApproximation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Explicit dyadic error bounds for the constructed integer halfline
approximation. The finite sum is over all scales up to log2(window width),
with exact coefficient two. All run lengths and tags are actual.
Canonical finite fiber sums and logarithm monotonicity retain pinned
Mathlib author/Apache2 attribution. This is not Heisenberg flatness. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 theorem localRunCharge_mono (S : Finset ℤ) {T U : Finset ℤ} (hTU : T⊆U) (j : ℕ) :
    localRunCharge S T j≤localRunCharge S U j := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨htag,hscale,hT⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨htag,hscale,hTU hT⟩

 theorem completeWindowRun_length_le (S : Finset ℤ) (u v p : ℤ)
    (hp : p∈completeWindowRunTags S u v) : runLength S p≤(v-u).toNat := by
  obtain ⟨htag,hup,hnv⟩ := Finset.mem_filter.mp hp
  have hn := (nextCrossing_spec htag).1
  unfold runLength
  omega

 theorem completeWindowRun_scale_le (S : Finset ℤ) (u v p : ℤ)
    (hp : p∈completeWindowRunTags S u v) : runScale S p≤Nat.log2 (v-u).toNat := by
  simp only [runScale,Nat.log2_eq_log_two]
  exact Nat.log_mono_right (completeWindowRun_length_le S u v p hp)

 theorem runLength_sum_le_dyadic_charges (S T : Finset ℤ) (J : Finset ℕ)
    (hT : T⊆runTags S) (hJ : ∀p∈T,runScale S p∈J) :
    (∑p∈T,runLength S p)≤∑j∈J,2^(j+1)*localRunCharge S T j := by
  have hgroup := Finset.sum_fiberwise_eq_sum_filter T J (runScale S)
    (fun p => (2 : ℕ)^(runScale S p+1))
  rw [Finset.filter_eq_self.mpr hJ] at hgroup
  calc
    _ ≤ ∑p∈T,2^(runScale S p+1) :=
      Finset.sum_le_sum (fun p hp => Nat.le_of_lt (runScale_bounds (hT hp)).2)
    _ = ∑j∈J,∑p∈T.filter (fun p => runScale S p=j),2^(runScale S p+1) := hgroup.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hf : localRunTags S T j=T.filter (fun p => runScale S p=j) := by
        ext p
        constructor
        · intro hp
          obtain ⟨_,hs,hpT⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpT,hs⟩
        · intro hp
          obtain ⟨hpT,hs⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hT hpT,hs,hpT⟩
      calc
        _ = ∑p∈T.filter (fun p => runScale S p=j),2^(j+1) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp [localRunCharge,hf,Nat.mul_comm]

 theorem exists_monotone_integer_dyadic_error (S : Finset ℤ) (u v : ℤ) (huv : u≤v) :
    ∃P : Set ℤ,IsMonotoneIntegerSet P ∧ (u∈P ↔ u∈S) ∧ (v∈P ↔ v∈S) ∧
      (windowDisagreement S P u v).card≤
        2*(∑j∈Finset.range (Nat.log2 (v-u).toNat+1),2^j*localRunCharge S (Ico u v) j) := by
  let T := completeWindowRunTags S u v
  let J := Finset.range (Nat.log2 (v-u).toNat+1)
  have hT : T⊆runTags S := fun p hp => (Finset.mem_filter.mp hp).1
  have hJ : ∀p∈T,runScale S p∈J := by
    intro p hp
    apply Finset.mem_range.mpr
    have h := completeWindowRun_scale_le S u v p hp
    omega
  have hwindow : T⊆Ico u v := by
    intro p hp
    obtain ⟨htag,hup,hnv⟩ := Finset.mem_filter.mp hp
    have hn := (nextCrossing_spec htag).1
    exact Finset.mem_Ico.mpr ⟨hup,by omega⟩
  obtain ⟨P,hP,hu,hv,herror⟩ := exists_monotone_integer_approximation_error S u v huv
  refine ⟨P,hP,hu,hv,?_⟩
  calc
    _ ≤ ∑p∈T,runLength S p := herror
    _ ≤ ∑j∈J,2^(j+1)*localRunCharge S T j := runLength_sum_le_dyadic_charges S T J hT hJ
    _ ≤ ∑j∈J,2^(j+1)*localRunCharge S (Ico u v) j := by
      exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (localRunCharge_mono S hwindow j))
    _ = 2*(∑j∈J,2^j*localRunCharge S (Ico u v) j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.localRunCharge_mono
#print axioms RicciVerification.L1Perimeter.IntegerRuns.completeWindowRun_length_le
#print axioms RicciVerification.L1Perimeter.IntegerRuns.completeWindowRun_scale_le
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runLength_sum_le_dyadic_charges
#print axioms RicciVerification.L1Perimeter.IntegerRuns.exists_monotone_integer_dyadic_error
