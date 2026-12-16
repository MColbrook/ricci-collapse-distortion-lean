module

public import RicciVerification.L1CutIsoperimetry
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual small-perimeter source balls for the NY finite-cut
regularization route. Each single-generator boundary lies in its true
two-layer word annulus. Radius telescoping and proved ball growth then
produce a genuine radius r in [R,2R] whose H5 horizontal perimeter is at
most 2834352 R^5. No boundary-growth, good-radius or packing theorem is
assumed. This does not assert the missing intrinsic corona decomposition. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

lemma wordBallCard_monotone {m r t : ℕ} (hrt : r ≤ t) : wordBallCard m r ≤ wordBallCard m t := by
  calc
    _ = (wordBallFinset m r).card := (wordBallFinset_card _ _).symm
    _ ≤ (wordBallFinset m t).card := by
      apply Finset.card_le_card
      intro h hh
      exact (mem_wordBallFinset h).mpr (wordBall_mono hrt ((mem_wordBallFinset h).mp hh))
    _ = _ := wordBallFinset_card _ _

/-- Actual cut support of one generator displacement lies in a genuine
word annulus, including at the first positive scale. -/
theorem word_ball_generator_boundary_le_annulus {m : ℕ} (r : ℕ) (s : Letter m) :
    rightBoundaryCard (wordBallFinset m (r+1)) s.value ≤ wordBallCard m (r+2)-wordBallCard m r := by
  classical
  let A := wordBallFinset m (r+1)
  let D := wordBallFinset m (r+2) \ wordBallFinset m r
  have hcut : Summable (fun h => |cutIndicator A (h*s.value)-cutIndicator A h|) :=
    right_cut_distance_summable A s.value
  have hDom : Summable (fun h : Point m => if h ∈ D then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := D) (fun h hh => by simp [hh])
  have htotal : (∑' h : Point m, if h ∈ D then (1 : ℝ) else 0)=(D.card : ℝ) := by
    rw [tsum_eq_sum (s := D) (fun h hh => by simp [hh])]
    simp
  have hpoint (h : Point m) : |cutIndicator A (h*s.value)-cutIndicator A h| ≤
      if h ∈ D then (1 : ℝ) else 0 := by
    by_cases hD : h ∈ D
    · by_cases hh : h ∈ A <;> by_cases hhs : h*s.value ∈ A <;> simp [hD,cutIndicator,hh,hhs]
    · have hzero : cutIndicator A (h*s.value)-cutIndicator A h=0 := by
        by_cases hin : h ∈ wordBallFinset m r
        · have hhA : h ∈ A := (mem_wordBallFinset h).mpr
            (wordBall_mono (by omega) ((mem_wordBallFinset h).mp hin))
          have hhsA : h*s.value ∈ A := (mem_wordBallFinset _).mpr
            (mul_mem_wordBall ((mem_wordBallFinset h).mp hin) ⟨[s],by simp,by simp⟩)
          simp [cutIndicator,hhA,hhsA]
        · have hout : h ∉ wordBallFinset m (r+2) := by
            intro hh
            exact hD (Finset.mem_sdiff.mpr ⟨hh,hin⟩)
          have hhA : h ∉ A := by
            intro hh
            exact hout ((mem_wordBallFinset h).mpr
              (wordBall_mono (by omega) ((mem_wordBallFinset h).mp hh)))
          have hhsA : h*s.value ∉ A := by
            intro hh
            have hb := mul_mem_wordBall ((mem_wordBallFinset _).mp hh)
              (inv_mem_wordBall (show s.value ∈ wordBall m 1 from ⟨[s],by simp,by simp⟩))
            apply hout
            apply (mem_wordBallFinset h).mpr
            simpa only [mul_inv_cancel_right] using hb
          simp [cutIndicator,hhA,hhsA]
      simp only [hzero,abs_zero,ite_eq_right hD,le_refl]
  have hs := Summable.tsum_le_tsum hpoint hcut hDom
  rw [right_cut_distance_eq_boundary,htotal] at hs
  have hsub : wordBallFinset m r ⊆ wordBallFinset m (r+2) := by
    intro h hh
    exact (mem_wordBallFinset h).mpr (wordBall_mono (by omega) ((mem_wordBallFinset h).mp hh))
  have hc : D.card=wordBallCard m (r+2)-wordBallCard m r := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hsub,wordBallFinset_card,wordBallFinset_card]
  rw [hc] at hs
  exact_mod_cast hs

theorem word_ball_horizontal_boundary_le_annulus (r : ℕ) :
    horizontalBoundaryCard (wordBallFinset 2 (r+1)) ≤
      8*(wordBallCard 2 (r+2)-wordBallCard 2 r) := by
  have hcard : Fintype.card (Letter 2)=8 := by decide
  unfold horizontalBoundaryCard
  calc
    _ ≤ ∑ _s : Letter 2, (wordBallCard 2 (r+2)-wordBallCard 2 r) :=
      Finset.sum_le_sum fun s _ => word_ball_generator_boundary_le_annulus r s
    _ = _ := by simp [hcard]

lemma sum_two_step_difference {a b : ℕ} (hab : a ≤ b) (c : ℕ → ℝ) :
    (∑ r ∈ Finset.Ico a b, (c (r+2)-c r)) = c (b+1)+c b-c (a+1)-c a := by
  have he (r : ℕ) : c (r+2)-c r=(c (r+1+1)-c (r+1))+(c (r+1)-c r) := by
    simp only [Nat.add_assoc]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_Ico_sub (f := fun r => c (r+1)) hab,
    Finset.sum_Ico_sub (f := c) hab]
  ring

/-- The actual sum of horizontal perimeters over R consecutive radii is
at most 16 times the cardinality of B3R. -/
theorem sum_word_ball_perimeter_le {R : ℕ} (hR : 1 ≤ R) :
    (∑ r ∈ Finset.Ico R (2*R), (horizontalBoundaryCard (wordBallFinset 2 (r+1)) : ℝ)) ≤
      16*(wordBallCard 2 (3*R) : ℝ) := by
  let c (r : ℕ) : ℝ := wordBallCard 2 r
  have hpoint (r : ℕ) : (horizontalBoundaryCard (wordBallFinset 2 (r+1)) : ℝ) ≤
      8*(c (r+2)-c r) := by
    have hb := word_ball_horizontal_boundary_le_annulus r
    have hm := wordBallCard_monotone (m := 2) (show r ≤ r+2 by omega)
    have hb' : (horizontalBoundaryCard (wordBallFinset 2 (r+1)) : ℝ) ≤
        ((8*(wordBallCard 2 (r+2)-wordBallCard 2 r) : ℕ) : ℝ) := by exact_mod_cast hb
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hm,c] using hb'
  have hb : c (2*R) ≤ c (3*R) := by dsimp [c];exact_mod_cast wordBallCard_monotone (m := 2) (show 2*R ≤ 3*R by omega)
  have hb' : c (2*R+1) ≤ c (3*R) := by dsimp [c];exact_mod_cast wordBallCard_monotone (m := 2) (show 2*R+1 ≤ 3*R by omega)
  have ha0 : 0 ≤ c R := by dsimp [c];positivity
  have ha1 : 0 ≤ c (R+1) := by dsimp [c];positivity
  calc
    _ ≤ ∑ r ∈ Finset.Ico R (2*R), 8*(c (r+2)-c r) := Finset.sum_le_sum fun r _ => hpoint r
    _ = 8*(c (2*R+1)+c (2*R)-c (R+1)-c R) := by
      rw [←Finset.mul_sum,sum_two_step_difference (by omega)]
    _ ≤ _ := by change _ ≤ 16*c (3*R);linarith

/-- A genuine small-perimeter H5 source ball exists at every scale.
Its radius lies in [R,2R] and its actual horizontal boundary has the
correct homogeneous R^5 bound, with one explicit absolute constant. -/
theorem exists_small_perimeter_word_ball {R : ℕ} (hR : 1 ≤ R) :
    ∃ r : ℕ, R ≤ r ∧ r ≤ 2*R ∧
      (horizontalBoundaryCard (wordBallFinset 2 r) : ℝ) ≤ 2834352*(R : ℝ)^5 := by
  have hI : (Finset.Ico R (2*R)).Nonempty := ⟨R,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨r,hr,hmin⟩ := (Finset.Ico R (2*R)).exists_min_image
    (fun r => horizontalBoundaryCard (wordBallFinset 2 (r+1))) hI
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have hminsum : (R : ℝ)*(horizontalBoundaryCard (wordBallFinset 2 (r+1)) : ℝ) ≤
      ∑ t ∈ Finset.Ico R (2*R), (horizontalBoundaryCard (wordBallFinset 2 (t+1)) : ℝ) := by
    calc
      _ = ∑ _t ∈ Finset.Ico R (2*R), (horizontalBoundaryCard (wordBallFinset 2 (r+1)) : ℝ) := by
        simp [Nat.card_Ico,show 2*R-R=R by omega]
      _ ≤ _ := Finset.sum_le_sum fun t ht => by exact_mod_cast hmin t ht
  have hcard : (wordBallCard 2 (3*R) : ℝ) ≤ 243*(3*(R : ℝ))^6 := by
    have hb := wordBallCard_upper_power 2 (3*R) (by omega)
    norm_num at hb
    exact_mod_cast hb
  have hr0 : R ≤ r := (Finset.mem_Ico.mp hr).1
  have hr1 : r < 2*R := (Finset.mem_Ico.mp hr).2
  refine ⟨r+1,by omega,by omega,?_⟩
  apply le_of_mul_le_mul_left (a := (R : ℝ)) _ hRp
  calc
    _ ≤ 16*(wordBallCard 2 (3*R) : ℝ) := hminsum.trans (sum_word_ball_perimeter_le hR)
    _ ≤ 16*(243*(3*(R : ℝ))^6) := mul_le_mul_of_nonneg_left hcard (by norm_num)
    _ = _ := by ring

#print axioms word_ball_generator_boundary_le_annulus
#print axioms sum_word_ball_perimeter_le
#print axioms exists_small_perimeter_word_ball

end
end RicciVerification.L1Perimeter
