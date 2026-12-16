module

public import RicciVerification.L1CutTranslation
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Genuine volume-sensitive truncation estimates for actual minimizing
cuts. Splitting A into A intersect T and A minus T charges only actual
A-edges crossing T. In a source ball this is bounded by the actual A
volume of a two-layer annulus. This is the density-recurrence ingredient,
not an assumed density conclusion or the all-cut NY inequality. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section Truncation
variable {G : Type*} [Group G] [DecidableEq G]

def cutRegionCross {G : Type*} [Group G] [DecidableEq G]
    (A T : Finset G) (g : G) : Finset G :=
  A.filter (fun x => ¬(x*g ∈ T ↔ x ∈ T))

lemma cut_truncation_distance_le (A T : Finset G) (g x : G) :
    |cutIndicator (A∩T) (x*g)-cutIndicator (A∩T) x|+
      |cutIndicator (A\T) (x*g)-cutIndicator (A\T) x| ≤
        |cutIndicator A (x*g)-cutIndicator A x|+
          2*(if x ∈ cutRegionCross A T g then (1 : ℝ) else 0) := by
  by_cases hxA : x ∈ A <;> by_cases hyA : x*g ∈ A <;>
    by_cases hxT : x ∈ T <;> by_cases hyT : x*g ∈ T <;>
    norm_num [cutRegionCross,cutIndicator,hxA,hyA,hxT,hyT]

/-- Genuine intersection/removal perimeter splitting, charging actual
cut points whose region membership changes along the actual right edge. -/
theorem right_boundary_truncation_le (A T : Finset G) (g : G) :
    rightBoundaryCard (A∩T) g+rightBoundaryCard (A\T) g ≤
      rightBoundaryCard A g+2*(cutRegionCross A T g).card := by
  let f (x : G) : ℝ := if x ∈ cutRegionCross A T g then 1 else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := cutRegionCross A T g)
    (fun x hx => by simp [f,hx])
  have hfSum : (∑' x : G, f x)=((cutRegionCross A T g).card : ℝ) := by
    rw [tsum_eq_sum (s := cutRegionCross A T g) (fun x hx => by simp [f,hx])]
    simp [f]
  have hi := right_cut_distance_summable (A∩T) g
  have hr := right_cut_distance_summable (A\T) g
  have ha := right_cut_distance_summable A g
  have h2 := Summable.mul_left (2 : ℝ) hf
  have hp := Summable.tsum_le_tsum (fun x => cut_truncation_distance_le A T g x)
    (hi.add hr) (ha.add h2)
  rw [Summable.tsum_add hi hr,Summable.tsum_add ha h2,
    Summable.tsum_mul_left 2 hf,hfSum] at hp
  simp only [right_cut_distance_eq_boundary] at hp
  exact_mod_cast hp

end Truncation

open RicciVerification.Lattice

def horizontalRegionCrossCard {m : ℕ} (A T : Finset (Point m)) : ℕ :=
  ∑ s : Letter m, (cutRegionCross A T s.value).card

theorem horizontal_boundary_truncation_le {m : ℕ} (A T : Finset (Point m)) :
    horizontalBoundaryCard (A∩T)+horizontalBoundaryCard (A\T) ≤
      horizontalBoundaryCard A+2*horizontalRegionCrossCard A T := by
  unfold horizontalBoundaryCard horizontalRegionCrossCard
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => right_boundary_truncation_le A T s.value

/-- Actual minimizing cuts have truncated perimeter controlled by the
volume-sensitive crossing charge of each allowed subregion. -/
theorem minimizing_cut_truncated_perimeter_le {m : ℕ} (A S T : Finset (Point m))
    (hmin : ∀ C : Finset (Point m), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hTS : T ⊆ S) :
    horizontalBoundaryCard (A∩T) ≤ 2*horizontalRegionCrossCard A T := by
  have hm := hmin (A\T) ((remove_is_cut_modification A T).trans hTS)
  have hp := horizontal_boundary_truncation_le A T
  omega

def localCutVolume (A : Finset (Point 2)) (a : Point 2) (R : ℕ) : ℕ :=
  (A∩leftWordBall a R).card

lemma localCutVolume_monotone (A : Finset (Point 2)) (a : Point 2) {r t : ℕ}
    (hrt : r ≤ t) : localCutVolume A a r ≤ localCutVolume A a t := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hA,hxB⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨hA,(mem_leftWordBall a x).mpr
    (wordBall_mono hrt ((mem_leftWordBall a x).mp hxB))⟩

lemma word_ball_region_cross_le_annulus (A : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (s : Letter 2) :
    (cutRegionCross A (leftWordBall a (r+1)) s.value).card ≤
      (A∩(leftWordBall a (r+2)\leftWordBall a r)).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxA,hchange⟩ := Finset.mem_filter.mp hx
  have hs : s.value ∈ wordBall 2 1 := ⟨[s],by simp,by simp⟩
  have hInner : x ∉ leftWordBall a r := by
    intro hxIn
    have hb := (mem_leftWordBall a x).mp hxIn
    have hxT : x ∈ leftWordBall a (r+1) := (mem_leftWordBall a x).mpr
      (wordBall_mono (by omega) hb)
    have hyT : x*s.value ∈ leftWordBall a (r+1) := (mem_leftWordBall a _).mpr
      (by simpa only [mul_assoc] using mul_mem_wordBall hb hs)
    exact hchange (iff_of_true hyT hxT)
  have hOuter : x ∈ leftWordBall a (r+2) := by
    by_contra hxOut
    have hxT : x ∉ leftWordBall a (r+1) := by
      intro hh
      exact hxOut ((mem_leftWordBall a x).mpr
        (wordBall_mono (by omega) ((mem_leftWordBall a x).mp hh)))
    have hyT : x*s.value ∉ leftWordBall a (r+1) := by
      intro hh
      have hb := mul_mem_wordBall ((mem_leftWordBall a _).mp hh) (inv_mem_wordBall hs)
      apply hxOut
      apply (mem_leftWordBall a x).mpr
      simpa [mul_assoc,Nat.add_assoc] using hb
    exact hchange (iff_of_false hyT hxT)
  exact Finset.mem_inter.mpr ⟨hxA,Finset.mem_sdiff.mpr ⟨hOuter,hInner⟩⟩

lemma cut_annulus_card (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    (A∩(leftWordBall a (r+2)\leftWordBall a r)).card=
      localCutVolume A a (r+2)-localCutVolume A a r := by
  have hEq : A∩(leftWordBall a (r+2)\leftWordBall a r)=
      (A∩leftWordBall a (r+2))\(A∩leftWordBall a r) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  rw [hEq,Finset.card_sdiff_of_subset]
  · rfl
  · intro x hx
    obtain ⟨hA,hB⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hA,(mem_leftWordBall a x).mpr
      (wordBall_mono (by omega) ((mem_leftWordBall a x).mp hB))⟩

/-- Actual H5 minimizing cuts satisfy the volume-sensitive truncation
recurrence at every allowed centered ball. No density is assumed. -/
theorem minimizing_cut_ball_perimeter_le (A S : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (hmin : ∀ C : Finset (Point 2), A ∆ C ⊆ S → horizontalBoundaryCard A ≤ horizontalBoundaryCard C)
    (hBall : leftWordBall a (r+1) ⊆ S) :
    horizontalBoundaryCard (A∩leftWordBall a (r+1)) ≤
      16*(localCutVolume A a (r+2)-localCutVolume A a r) := by
  have hp := minimizing_cut_truncated_perimeter_le A S (leftWordBall a (r+1)) hmin hBall
  have hCross : horizontalRegionCrossCard A (leftWordBall a (r+1)) ≤
      8*(localCutVolume A a (r+2)-localCutVolume A a r) := by
    unfold horizontalRegionCrossCard
    calc
      _ ≤ ∑ _s : Letter 2, (A∩(leftWordBall a (r+2)\leftWordBall a r)).card :=
        Finset.sum_le_sum fun s _ => word_ball_region_cross_le_annulus A a r s
      _ = _ := by rw [cut_annulus_card];simp [show Fintype.card (Letter 2)=8 by decide]
  omega

#print axioms right_boundary_truncation_le
#print axioms minimizing_cut_truncated_perimeter_le
#print axioms word_ball_region_cross_le_annulus
#print axioms minimizing_cut_ball_perimeter_le

end
end RicciVerification.L1Perimeter
