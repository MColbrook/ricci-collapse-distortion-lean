module

public import RicciVerification.L1WordPoincare
public import RicciVerification.L1LatticeBoundary
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Genuine finite-cut relative isoperimetry on the actual source word
balls, derived from the proved path-traffic Poincare bound. Both source
ranks and every positive integer radius have one absolute constant.
No isoperimetric, expansion, packing or NY assertion is assumed. This
supports the remaining NY cut regularization/corona construction. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section FiniteCut
variable {X : Type*} [DecidableEq X]

def insideCard (S A : Finset X) : ℕ := (S.filter (fun x => x ∈ A)).card
def outsideCard (S A : Finset X) : ℕ := (S.filter (fun x => x ∉ A)).card

lemma insideCard_add_outsideCard (S A : Finset X) :
    insideCard S A+outsideCard S A=S.card := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ A)

/-- Exact counting of opposite sides of every finite cut. -/
theorem finite_cut_pair_count (S A : Finset X) :
    (∑ k ∈ S, ∑ h ∈ S, ‖cutIndicator A h-cutIndicator A k‖) =
      2*(insideCard S A : ℝ)*(outsideCard S A : ℝ) := by
  have hinner (k : X) :
      (∑ h ∈ S, ‖cutIndicator A h-cutIndicator A k‖) =
        if k ∈ A then (outsideCard S A : ℝ) else (insideCard S A : ℝ) := by
    by_cases hk : k ∈ A
    · have hp (h : X) : ‖cutIndicator A h-cutIndicator A k‖ =
          if h ∉ A then (1 : ℝ) else 0 := by
        by_cases hh : h ∈ A <;> simp [cutIndicator,hk,hh]
      simp_rw [hp]
      simp only [Finset.sum_boole,ite_eq_left hk,outsideCard]
    · have hp (h : X) : ‖cutIndicator A h-cutIndicator A k‖ =
          if h ∈ A then (1 : ℝ) else 0 := by
        by_cases hh : h ∈ A <;> simp [cutIndicator,hk,hh]
      simp_rw [hp]
      simp only [Finset.sum_boole,ite_eq_right hk,insideCard]
  simp_rw [hinner]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul,insideCard,outsideCard]
  ring

lemma finite_cut_min_count_le (S A : Finset X) :
    (S.card : ℝ)*(min (insideCard S A) (outsideCard S A) : ℕ) ≤
      ∑ k ∈ S, ∑ h ∈ S, ‖cutIndicator A h-cutIndicator A k‖ := by
  rw [finite_cut_pair_count]
  have he : (insideCard S A : ℝ)+(outsideCard S A : ℝ)=(S.card : ℝ) := by
    exact_mod_cast insideCard_add_outsideCard S A
  rcases le_total (insideCard S A) (outsideCard S A) with hab | hba
  · rw [Nat.min_eq_left hab]
    have hR : (insideCard S A : ℝ) ≤ outsideCard S A := by exact_mod_cast hab
    have h0 : (0 : ℝ) ≤ insideCard S A := Nat.cast_nonneg _
    nlinarith [h0]
  · rw [Nat.min_eq_right hba]
    have hR : (outsideCard S A : ℝ) ≤ insideCard S A := by exact_mod_cast hba
    have h0 : (0 : ℝ) ≤ outsideCard S A := Nat.cast_nonneg _
    nlinarith [h0]

end FiniteCut

section GroupCut
variable {G : Type*} [Group G] [DecidableEq G]

lemma right_cut_distance_summable (A : Finset G) (g : G) :
    Summable (fun x : G => |cutIndicator A (x*g)-cutIndicator A x|) := by
  classical
  apply summable_of_ne_finset_zero (s := A ∪ A.image (fun x => x*g⁻¹))
  intro x hx
  have hA : x ∉ A := fun h => hx (Finset.mem_union_left _ h)
  have hgA : x*g ∉ A := by
    intro h
    apply hx
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨x*g,h,by simp [mul_assoc]⟩
  simp [cutIndicator,hA,hgA]

end GroupCut

open RicciVerification.Lattice

/-- The actual local horizontal cut sum is bounded by the actual global
finite horizontal boundary cardinality, with the right source orientation. -/
theorem local_cut_energy_le_boundary {m : ℕ} (A : Finset (Point m)) (R : ℕ) :
    wordHorizontalEnergy (cutIndicator A) R ≤ (horizontalBoundaryCard A : ℝ) := by
  unfold wordHorizontalEnergy horizontalBoundaryCard
  rw [Finset.sum_comm]
  simp only [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro s hs
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ ∑' x : Point m, |cutIndicator A (x*s.value)-cutIndicator A x| :=
      Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (right_cut_distance_summable A s.value)
    _ = _ := right_cut_distance_eq_boundary A s.value

/-- Genuine relative isoperimetry of arbitrary finite source cuts, with
one absolute constant for m=1,2. The smaller side in B_R is bounded by
2*C_growth*R times the actual horizontal boundary, at every R>=1. -/
theorem source_cut_relative_isoperimetry {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 1 ≤ R)
    (A : Finset (Point m)) :
    (min (insideCard (wordBallFinset m R) A) (outsideCard (wordBallFinset m R) A) : ℕ) ≤
      (2 : ℝ)*(ballRatioConstant : ℝ)*(R : ℝ)*(horizontalBoundaryCard A : ℝ) := by
  let S := wordBallFinset m R
  let M : ℝ := ((min (insideCard S A) (outsideCard S A) : ℕ) : ℝ)
  have hN : (0 : ℝ) < wordBallCard m R := by exact_mod_cast wordBallCard_pos m R
  have hratioNat : wordBallCard m (2*R) ≤ ballRatioConstant*wordBallCard m R := by
    have hb : wordBallCard m (2*R) ≤ wordBallCard m (21*R) := by
      calc
        _ = (wordBallFinset m (2*R)).card := (wordBallFinset_card _ _).symm
        _ ≤ (wordBallFinset m (21*R)).card := by
          apply Finset.card_le_card
          intro h hh
          exact (mem_wordBallFinset h).mpr (wordBall_mono (by omega) ((mem_wordBallFinset h).mp hh))
        _ = _ := wordBallFinset_card _ _
    exact hb.trans (wordBallCard_twentyOne hm hR)
  have hratio : (wordBallCard m (2*R) : ℝ) ≤ (ballRatioConstant : ℝ)*(wordBallCard m R : ℝ) := by
    exact_mod_cast hratioNat
  have hmin := finite_cut_min_count_le S A
  have hp := two_ball_l1_poincare (cutIndicator A) R R
  simp only [show R+R=2*R by omega,show R+2*R=3*R by omega] at hp
  have hE := local_cut_energy_le_boundary A (3*R)
  have hE0 := wordHorizontalEnergy_nonneg (cutIndicator A) (3*R)
  change M ≤ _
  apply le_of_mul_le_mul_left (a := (wordBallCard m R : ℝ)) _ hN
  calc
    _ = (S.card : ℝ)*M := by dsimp [S];rw [wordBallFinset_card]
    _ ≤ ∑ k ∈ S, ∑ h ∈ S, ‖cutIndicator A h-cutIndicator A k‖ := hmin
    _ ≤ (wordBallCard m (2*R) : ℝ)*(2*R : ℕ)*wordHorizontalEnergy (cutIndicator A) (3*R) := hp
    _ ≤ ((ballRatioConstant : ℝ)*(wordBallCard m R : ℝ))*(2*R : ℕ)*
        (horizontalBoundaryCard A : ℝ) := by gcongr
    _ = _ := by push_cast;ring

#print axioms finite_cut_pair_count
#print axioms local_cut_energy_le_boundary
#print axioms source_cut_relative_isoperimetry

end
end RicciVerification.L1Perimeter
