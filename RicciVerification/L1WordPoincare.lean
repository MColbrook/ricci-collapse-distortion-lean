module

public import RicciVerification.L1WordBallPacking
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Genuine finite L1 Poincare/path-traffic estimates on the actual source
word balls. Actual word witnesses, injective translations and the canonical
finite-sum triangle inequality are used. No Poincare, cutoff, expansion
or spectral estimate is an assumption. These estimates are inputs to the
remaining NY localization and cut regularization arguments. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

variable {E : Type*} [NormedAddCommGroup E]

def wordHorizontalEnergy {m : ℕ} (F : Point m → E) (R : ℕ) : ℝ :=
  ∑ h ∈ wordBallFinset m R, ∑ s : Letter m, ‖F (h*s.value)-F h‖

lemma wordHorizontalEnergy_nonneg {m : ℕ} (F : Point m → E) (R : ℕ) :
    0 ≤ wordHorizontalEnergy F R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma wordHorizontalEnergy_mono {m R S : ℕ} (F : Point m → E) (hRS : R ≤ S) :
    wordHorizontalEnergy F R ≤ wordHorizontalEnergy F S := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h hh
    exact (mem_wordBallFinset h).mpr (wordBall_mono hRS ((mem_wordBallFinset h).mp hh))
  · intro h hh hn
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma wordHorizontalEnergy_single {m : ℕ} (F : Point m → E) (R : ℕ) (s : Letter m) :
    (∑ h ∈ wordBallFinset m R, ‖F (h*s.value)-F h‖) ≤ wordHorizontalEnergy F R := by
  apply Finset.sum_le_sum
  intro h hh
  exact Finset.single_le_sum (f := fun s : Letter m => ‖F (h*s.value)-F h‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ s)

/-- Canonical injective finite-sum comparison applied to actual balls. -/
theorem word_ball_sum_map_le {m r t : ℕ} (φ : Point m → Point m)
    (hinj : Function.Injective φ)
    (hφ : ∀ h ∈ wordBall m r, φ h ∈ wordBall m t)
    (u : Point m → ℝ) (hu : ∀ h, 0 ≤ u h) :
    (∑ h ∈ wordBallFinset m r, u (φ h)) ≤ ∑ h ∈ wordBallFinset m t, u h := by
  classical
  apply Finset.sum_le_sum_of_injOn φ hinj.injOn
  · intro h hh
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
    exact (mem_wordBallFinset _).mpr (hφ k ((mem_wordBallFinset _).mp hk))
  · intro h hh
    exact le_rfl
  · intro h hh hn
    exact hu h

/-- Aggregate traffic for one actual word. Translated starting vertices
are reindexed injectively at each step, so no extra ball cardinality is
lost in the edge sum. -/
theorem translated_word_sum_norm_le {m : ℕ} (F : Point m → E)
    (w : List (Letter m)) (R : ℕ) :
    (∑ h ∈ wordBallFinset m R, ‖F (h*evaluate w)-F h‖) ≤
      (w.length : ℝ)*wordHorizontalEnergy F (R+w.length) := by
  induction w generalizing R with
  | nil => simp
  | cons s w ih =>
    have hp (h : Point m) : ‖F (h*evaluate (s::w))-F h‖ ≤
        ‖F ((h*s.value)*evaluate w)-F (h*s.value)‖+‖F (h*s.value)-F h‖ := by
      simpa only [dist_eq_norm,evaluate_cons,mul_assoc] using
        dist_triangle (F ((h*s.value)*evaluate w)) (F (h*s.value)) (F h)
    have hshift : (∑ h ∈ wordBallFinset m R,
        ‖F ((h*s.value)*evaluate w)-F (h*s.value)‖) ≤
        ∑ h ∈ wordBallFinset m (R+1), ‖F (h*evaluate w)-F h‖ := by
      have hφ (h : Point m) (hh : h ∈ wordBall m R) : h*s.value ∈ wordBall m (R+1) :=
        mul_mem_wordBall hh ⟨[s],by simp,by simp⟩
      exact word_ball_sum_map_le (fun h => h*s.value) (fun _ _ he => mul_right_cancel he)
        hφ (fun h => ‖F (h*evaluate w)-F h‖) (fun _ => norm_nonneg _)
    have hrad : R+1+w.length=R+(s::w).length := by simp;omega
    have he := (wordHorizontalEnergy_single F R s).trans
      (wordHorizontalEnergy_mono F (show R ≤ R+(s::w).length by omega))
    calc
      _ ≤ ∑ h ∈ wordBallFinset m R,
          (‖F ((h*s.value)*evaluate w)-F (h*s.value)‖+‖F (h*s.value)-F h‖) :=
        Finset.sum_le_sum fun h _ => hp h
      _ = (∑ h ∈ wordBallFinset m R, ‖F ((h*s.value)*evaluate w)-F (h*s.value)‖)+
          ∑ h ∈ wordBallFinset m R, ‖F (h*s.value)-F h‖ := Finset.sum_add_distrib
      _ ≤ (w.length : ℝ)*wordHorizontalEnergy F (R+1+w.length)+
          wordHorizontalEnergy F (R+(s::w).length) := add_le_add (hshift.trans (ih (R+1))) he
      _ = _ := by rw [hrad];simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring

/-- Two-ball finite Poincare bound with exact radii. For A=13R,B=2R,
all edge starts lie in B17R, as required by the source local inequality. -/
theorem two_ball_l1_poincare {m : ℕ} (F : Point m → E) (A B : ℕ) :
    (∑ k ∈ wordBallFinset m B, ∑ h ∈ wordBallFinset m A, ‖F h-F k‖) ≤
      (wordBallCard m (A+B) : ℝ)*(A+B : ℕ)*wordHorizontalEnergy F (A+2*B) := by
  have hreindex (k : Point m) (hk : k ∈ wordBallFinset m B) :
      (∑ h ∈ wordBallFinset m A, ‖F h-F k‖) ≤
        ∑ v ∈ wordBallFinset m (A+B), ‖F (k*v)-F k‖ := by
    have hb := word_ball_sum_map_le (fun h => k⁻¹*h) (fun _ _ he => mul_left_cancel he)
      (fun h hh => wordBall_mono (show B+A ≤ A+B by omega)
        (mul_mem_wordBall (inv_mem_wordBall ((mem_wordBallFinset k).mp hk)) hh))
      (fun v => ‖F (k*v)-F k‖) (fun _ => norm_nonneg _)
    simpa only [mul_inv_cancel_left] using hb
  have hv (v : Point m) (hv : v ∈ wordBallFinset m (A+B)) :
      (∑ k ∈ wordBallFinset m B, ‖F (k*v)-F k‖) ≤
        (A+B : ℕ)*wordHorizontalEnergy F (A+2*B) := by
    obtain ⟨w,hw,rfl⟩ := (mem_wordBallFinset v).mp hv
    have hb := translated_word_sum_norm_le F w B
    have hE := wordHorizontalEnergy_mono F (show B+w.length ≤ A+2*B by omega)
    have hlen : (w.length : ℝ) ≤ (A+B : ℕ) := by exact_mod_cast hw
    calc
      _ ≤ (w.length : ℝ)*wordHorizontalEnergy F (B+w.length) := hb
      _ ≤ (w.length : ℝ)*wordHorizontalEnergy F (A+2*B) :=
        mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hlen (wordHorizontalEnergy_nonneg _ _)
  calc
    _ ≤ ∑ k ∈ wordBallFinset m B, ∑ v ∈ wordBallFinset m (A+B), ‖F (k*v)-F k‖ :=
      Finset.sum_le_sum fun k hk => hreindex k hk
    _ = ∑ v ∈ wordBallFinset m (A+B), ∑ k ∈ wordBallFinset m B, ‖F (k*v)-F k‖ :=
      Finset.sum_comm
    _ ≤ ∑ _v ∈ wordBallFinset m (A+B), (A+B : ℕ)*wordHorizontalEnergy F (A+2*B) :=
      Finset.sum_le_sum fun v hv' => hv v hv'
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,wordBallFinset_card];ring

#print axioms word_ball_sum_map_le
#print axioms translated_word_sum_norm_le
#print axioms two_ball_l1_poincare

end
end RicciVerification.L1Perimeter
