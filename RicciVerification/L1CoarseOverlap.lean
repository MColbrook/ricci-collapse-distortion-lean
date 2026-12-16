module

public import RicciVerification.LatticeCoarsePacking
public import RicciVerification.L1CutTranslation
import Mathlib.Tactic.Ring

/-! Finite bounded-overlap sums and actual H5 coarse-ball energy.
The multiplicity bound follows from proved packing of actual dilated
centers at every positive integer scale. Edge starts remain in the exact
larger ball R+C*k, with original right-generator order. The target is any
normed additive group, without completeness. No regularity, compactness
or endpoint conclusion is assumed. Primary GPT-6 assembly reuses pinned
Mathlib finite sums and the owned source packing/energy definitions,
retaining original author and Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

theorem finite_overlap_nonnegative_sum {X I : Type*} [DecidableEq X] [DecidableEq I]
    (T : Finset X) (S : Finset I) (B : I→Finset X) (f : X→ℝ) (M : ℕ)
    (hf : ∀x,0≤f x) (hsub : ∀i∈S,B i⊆T)
    (hmult : ∀x∈T,(S.filter (fun i => x∈B i)).card≤M) :
    (∑i∈S,∑x∈B i,f x)≤(M : ℝ)*∑x∈T,f x := by
  classical
  have hfilter (i : I) (hi : i∈S) : T.filter (fun x => x∈B i)=B i := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hx
      exact ⟨hsub i hi hx,hx⟩
  calc
    _ = ∑i∈S,∑x∈T,if x∈B i then f x else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter,hfilter i hi]
    _ = ∑x∈T,∑i∈S,if x∈B i then f x else 0 := Finset.sum_comm
    _ = ∑x∈T,((S.filter (fun i => x∈B i)).card : ℝ)*f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑x∈T,(M : ℝ)*f x := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult x hx) (hf x)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem leftWordBall_mem_comm {m R : ℕ} (a b : Point m) :
    a∈leftWordBall b R ↔ b∈leftWordBall a R := by
  constructor
  · intro h
    apply (mem_leftWordBall a b).mpr
    have hi := inv_mem_wordBall ((mem_leftWordBall b a).mp h)
    simpa only [mul_inv_rev,inv_inv] using hi
  · intro h
    apply (mem_leftWordBall b a).mpr
    have hi := inv_mem_wordBall ((mem_leftWordBall a b).mp h)
    simpa only [mul_inv_rev,inv_inv] using hi

theorem leftWordBall_subset_of_center_mem {m R T : ℕ} {a b : Point m}
    (hb : b∈leftWordBall a R) : leftWordBall b T⊆leftWordBall a (R+T) := by
  intro x hx
  apply (mem_leftWordBall a x).mpr
  have h := mul_mem_wordBall ((mem_leftWordBall a b).mp hb) ((mem_leftWordBall b x).mp hx)
  simpa only [mul_assoc,mul_inv_cancel_left] using h

theorem integerDilated_ball_overlap_card (C : ℕ) {k : ℕ} (hk : 1≤k)
    (S : Finset (Point 2))
    (hS : ∀g∈S,∃p : Point 2,integerDilate (k : ℤ) p=g) (x : Point 2) :
    (S.filter (fun g => x∈leftWordBall g (C*k))).card≤coarsePackingConstant C := by
  classical
  exact integerDilated_centers_local_card_bound C hk x
    (S.filter (fun g => x∈leftWordBall g (C*k)))
    (fun g hg => hS g (Finset.mem_filter.mp hg).1)
    (fun g hg => (leftWordBall_mem_comm x g).mp (Finset.mem_filter.mp hg).2)

theorem integerDilated_local_energy_sum {E : Type*} [NormedAddCommGroup E]
    (F : Point 2→E) (C : ℕ) {k R : ℕ} (hk : 1≤k)
    (a : Point 2) (S : Finset (Point 2))
    (hS : ∀g∈S,∃p : Point 2,integerDilate (k : ℤ) p=g)
    (hball : ∀g∈S,g∈leftWordBall a R) :
    (∑g∈S,leftHorizontalEnergy F g (C*k))≤
      (coarsePackingConstant C : ℝ)*leftHorizontalEnergy F a (R+C*k) := by
  classical
  exact finite_overlap_nonnegative_sum (leftWordBall a (R+C*k)) S
    (fun g => leftWordBall g (C*k))
    (fun x => ∑s : Letter 2,‖F (x*s.value)-F x‖) (coarsePackingConstant C)
    (fun x => Finset.sum_nonneg fun s _ => norm_nonneg _)
    (fun g hg => leftWordBall_subset_of_center_mem (hball g hg))
    (fun x _ => integerDilated_ball_overlap_card C hk S hS x)

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.finite_overlap_nonnegative_sum
#print axioms RicciVerification.L1Perimeter.leftWordBall_mem_comm
#print axioms RicciVerification.L1Perimeter.leftWordBall_subset_of_center_mem
#print axioms RicciVerification.L1Perimeter.integerDilated_ball_overlap_card
#print axioms RicciVerification.L1Perimeter.integerDilated_local_energy_sum
