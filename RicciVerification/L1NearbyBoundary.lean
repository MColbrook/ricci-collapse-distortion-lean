module

public import RicciVerification.L1CutRegularScales
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Genuine nearby source crossing edges from true small-side volumes.
Actual finite generator words are followed until their first predicate
change; BOTH endpoints are controlled by the original actual word ball.
No boundary accessibility, connectedness or geometric conclusion is
assumed. This supplies the real low-volume bad-scale argument. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- An ACTUAL source word leaving any predicate crosses a real signed
horizontal edge, with both endpoints within its original word budget. -/
theorem exists_word_predicate_crossing {m : ℕ} (P : Point m → Prop) (w : List (Letter m))
    (a : Point m) (ha : P a) (hEnd : ¬P (a*evaluate w)) :
    ∃ (y : Point m) (s : Letter m), P y ∧ ¬P (y*s.value) ∧
      a⁻¹*y ∈ wordBall m w.length ∧ a⁻¹*(y*s.value) ∈ wordBall m w.length := by
  classical
  induction w generalizing a with
  | nil => exact False.elim (hEnd (by simpa using ha))
  | cons s w ih =>
    by_cases hNext : P (a*s.value)
    · have hEnd' : ¬P ((a*s.value)*evaluate w) := by simpa only [evaluate_cons,mul_assoc] using hEnd
      obtain ⟨y,t,hy,hyt,hY,hYt⟩ := ih (a*s.value) hNext hEnd'
      have hs : s.value ∈ wordBall m 1 := ⟨[s],by simp,by simp⟩
      have hbY := mul_mem_wordBall hs hY
      have hbYt := mul_mem_wordBall hs hYt
      refine ⟨y,t,hy,hyt,?_,?_⟩
      · simpa only [List.length_cons,mul_inv_rev,mul_assoc,mul_inv_cancel_left,Nat.add_comm] using hbY
      · simpa only [List.length_cons,mul_inv_rev,mul_assoc,mul_inv_cancel_left,Nat.add_comm] using hbYt
    · refine ⟨a,s,ha,hNext,?_,?_⟩
      · simpa only [inv_mul_cancel] using one_mem_wordBall m (s::w).length
      · have hs : s.value ∈ wordBall m 1 := ⟨[s],by simp,by simp⟩
        simpa only [inv_mul_cancel_left] using wordBall_mono (show 1 ≤ (s::w).length by simp) hs

/-- True actual word-ball reachability gives a genuine predicate
crossing with BOTH endpoint distances bounded, in every source rank. -/
theorem exists_word_ball_predicate_crossing {m ρ : ℕ} (P : Point m → Prop) (a b : Point m)
    (ha : P a) (hb : ¬P b) (hPath : a⁻¹*b ∈ wordBall m ρ) :
    ∃ (y : Point m) (s : Letter m), P y ∧ ¬P (y*s.value) ∧
      a⁻¹*y ∈ wordBall m ρ ∧ a⁻¹*(y*s.value) ∈ wordBall m ρ := by
  obtain ⟨w,hw,he⟩ := hPath
  have hEnd : ¬P (a*evaluate w) := by simpa only [he,mul_inv_cancel_left] using hb
  obtain ⟨y,s,hy,hys,hY,hYs⟩ := exists_word_predicate_crossing P w a ha hEnd
  exact ⟨y,s,hy,hys,wordBall_mono hw hY,wordBall_mono hw hYs⟩

/-- A TRUE small interior volume forces a genuine nearby source
crossing edge. No abstract boundary or accessibility hypothesis is used. -/
theorem exists_nearby_boundary_of_small_inside (A : Finset (Point 2)) (a : Point 2)
    (ha : a ∈ A) {ρ R : ℕ} (hρR : ρ ≤ R)
    (hSmall : localCutVolume A a R < wordBallCard 2 ρ) :
    ∃ (y : Point 2) (s : Letter 2), y ∈ A ∧ y*s.value ∉ A ∧
      a⁻¹*y ∈ wordBall 2 ρ ∧ a⁻¹*(y*s.value) ∈ wordBall 2 ρ := by
  classical
  have hNot : ¬leftWordBall a ρ ⊆ A := by
    intro hAll
    have hSub : leftWordBall a ρ ⊆ A∩leftWordBall a R := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hAll hx,(mem_leftWordBall a x).mpr
        (wordBall_mono hρR ((mem_leftWordBall a x).mp hx))⟩
    have hCard := Finset.card_le_card hSub
    rw [leftWordBall_card] at hCard
    change wordBallCard 2 ρ ≤ localCutVolume A a R at hCard
    omega
  change ¬∀ x ∈ leftWordBall a ρ, x ∈ A at hNot
  push Not at hNot
  obtain ⟨b,hb,hbA⟩ := hNot
  exact exists_word_ball_predicate_crossing (fun x => x ∈ A) a b ha hbA ((mem_leftWordBall a b).mp hb)

/-- The exterior case still returns an actual edge oriented FROM the cut
TO its exterior; inverse-letter algebra and both endpoint budgets prove
this without treating the infinite complement as a finite cut. -/
theorem exists_nearby_boundary_of_small_outside (A : Finset (Point 2)) (a : Point 2)
    (ha : a ∉ A) {ρ R : ℕ} (hρR : ρ ≤ R)
    (hSmall : localOutsideVolume A a R < wordBallCard 2 ρ) :
    ∃ (y : Point 2) (s : Letter 2), y ∈ A ∧ y*s.value ∉ A ∧
      a⁻¹*y ∈ wordBall 2 ρ ∧ a⁻¹*(y*s.value) ∈ wordBall 2 ρ := by
  classical
  have hNot : ¬∀ x ∈ leftWordBall a ρ, x ∉ A := by
    intro hAll
    have hSub : leftWordBall a ρ ⊆ leftWordBall a R\A := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨(mem_leftWordBall a x).mpr
        (wordBall_mono hρR ((mem_leftWordBall a x).mp hx)),hAll x hx⟩
    have hCard := Finset.card_le_card hSub
    rw [leftWordBall_card] at hCard
    change wordBallCard 2 ρ ≤ localOutsideVolume A a R at hCard
    omega
  push Not at hNot
  obtain ⟨b,hb,hbA⟩ := hNot
  obtain ⟨y,s,hy,hys,hY,hYs⟩ := exists_word_ball_predicate_crossing (fun x => x ∉ A)
    a b ha (by simpa using hbA) ((mem_leftWordBall a b).mp hb)
  have hIn : y*s.value ∈ A := not_not.mp hys
  refine ⟨y*s.value,s.reverse,hIn,?_,hYs,?_⟩
  · simpa only [Letter.value_reverse,mul_inv_cancel_right] using hy
  · simpa only [Letter.value_reverse,mul_inv_cancel_right] using hY

#print axioms exists_word_predicate_crossing
#print axioms exists_word_ball_predicate_crossing
#print axioms exists_nearby_boundary_of_small_inside
#print axioms exists_nearby_boundary_of_small_outside

end
end RicciVerification.L1Perimeter
