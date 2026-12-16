module

public import RicciVerification.L1WordPoincare
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Genuine finite-ball mean subtraction and the exact 13R/2R/17R
Poincare bound needed by NY localization. The target is an arbitrary real
normed space, the mean is an actual finite vector average, and all growth
constants are proved for the source word balls. No mean, Poincare or
localization conclusion is an assumption. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wordBallMean {m : ℕ} (F : Point m → E) (R : ℕ) : E :=
  (wordBallCard m R : ℝ)⁻¹ • ∑ h ∈ wordBallFinset m R, F h

/-- Actual pointwise finite-average deviation bound. -/
theorem wordBallMean_norm_sub_le {m : ℕ} (F : Point m → E) (R : ℕ) (x : Point m) :
    ‖F x-wordBallMean F R‖ ≤ (wordBallCard m R : ℝ)⁻¹ *
      ∑ k ∈ wordBallFinset m R, ‖F x-F k‖ := by
  have hN : (0 : ℝ) < wordBallCard m R := by exact_mod_cast wordBallCard_pos m R
  have hconst : (∑ _k ∈ wordBallFinset m R, F x) = (wordBallCard m R : ℝ) • F x := by
    rw [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,wordBallFinset_card]
  have he : F x-wordBallMean F R = (wordBallCard m R : ℝ)⁻¹ •
      ∑ k ∈ wordBallFinset m R, (F x-F k) := by
    rw [Finset.sum_sub_distrib,hconst,smul_sub,smul_smul,inv_mul_cancel₀ hN.ne',one_smul]
    rfl
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)

/-- True two-ball mean Poincare inequality, with actual finite averaging
and the exact source word-path radius A+2B. -/
theorem wordBallMean_sum_norm_sub_le {m : ℕ} (F : Point m → E) (A B : ℕ) :
    (∑ h ∈ wordBallFinset m A, ‖F h-wordBallMean F B‖) ≤
      (wordBallCard m B : ℝ)⁻¹ * (wordBallCard m (A+B) : ℝ) * (A+B : ℕ) *
        wordHorizontalEnergy F (A+2*B) := by
  have hN : (0 : ℝ) < wordBallCard m B := by exact_mod_cast wordBallCard_pos m B
  calc
    _ ≤ ∑ h ∈ wordBallFinset m A, (wordBallCard m B : ℝ)⁻¹ *
        ∑ k ∈ wordBallFinset m B, ‖F h-F k‖ :=
      Finset.sum_le_sum fun h _ => wordBallMean_norm_sub_le F B h
    _ = (wordBallCard m B : ℝ)⁻¹ *
        ∑ k ∈ wordBallFinset m B, ∑ h ∈ wordBallFinset m A, ‖F h-F k‖ := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ (wordBallCard m B : ℝ)⁻¹ *
        ((wordBallCard m (A+B) : ℝ)*(A+B : ℕ)*wordHorizontalEnergy F (A+2*B)) :=
      mul_le_mul_of_nonneg_left (two_ball_l1_poincare F A B) (inv_nonneg.mpr hN.le)
    _ = _ := by ring

/-- Actual uniform mean-subtraction bound used by the source local
inequalities. The constant is independent of every map, scale, and target. -/
theorem source_mean_poincare {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 1 ≤ R)
    (F : Point m → E) :
    (∑ h ∈ wordBallFinset m (13*R), ‖F h-wordBallMean F (2*R)‖) ≤
      15*(ballRatioConstant : ℝ)*(R : ℝ)*wordHorizontalEnergy F (17*R) := by
  have hN : (0 : ℝ) < wordBallCard m (2*R) := by exact_mod_cast wordBallCard_pos m (2*R)
  have hrNat : wordBallCard m (15*R) ≤ ballRatioConstant*wordBallCard m (2*R) := by
    have hb : wordBallCard m (15*R) ≤ wordBallCard m (21*(2*R)) := by
      calc
        _ = (wordBallFinset m (15*R)).card := (wordBallFinset_card _ _).symm
        _ ≤ (wordBallFinset m (21*(2*R))).card := by
          apply Finset.card_le_card
          intro h hh
          exact (mem_wordBallFinset h).mpr (wordBall_mono (by omega) ((mem_wordBallFinset h).mp hh))
        _ = _ := wordBallFinset_card _ _
    exact hb.trans (wordBallCard_twentyOne hm (show 1 ≤ 2*R by omega))
  have hr : (wordBallCard m (15*R) : ℝ) ≤
      (ballRatioConstant : ℝ)*(wordBallCard m (2*R) : ℝ) := by exact_mod_cast hrNat
  have hE0 := wordHorizontalEnergy_nonneg F (17*R)
  have hp := wordBallMean_sum_norm_sub_le F (13*R) (2*R)
  simp only [show 13*R+2*R=15*R by omega,show 13*R+2*(2*R)=17*R by omega] at hp
  calc
    _ ≤ (wordBallCard m (2*R) : ℝ)⁻¹ * (wordBallCard m (15*R) : ℝ) * (15*R : ℕ) *
        wordHorizontalEnergy F (17*R) := hp
    _ ≤ (wordBallCard m (2*R) : ℝ)⁻¹ *
        ((ballRatioConstant : ℝ)*(wordBallCard m (2*R) : ℝ)) * (15*R : ℕ) *
          wordHorizontalEnergy F (17*R) := by gcongr
    _ = _ := by push_cast;field_simp [hN.ne'] <;> ring

#print axioms wordBallMean_norm_sub_le
#print axioms wordBallMean_sum_norm_sub_le
#print axioms source_mean_poincare

end
end RicciVerification.L1Perimeter
