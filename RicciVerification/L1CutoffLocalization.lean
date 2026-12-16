module

public import RicciVerification.L1MeanPoincare
public import RicciVerification.HilbertLocalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine q=1 finite localization at the source's exact central/edge
radii. The actual cutoff averages B11R,...,B12R-1 and subtracts the actual
mean on B2R. Proved word traffic controls the amplitude on B13R using
edges in B17R. The result is a real finitely supported map with all source
central pairs retained and its actual global horizontal L1 energy bounded
by the original varying-edge sum on B21R. No NY, spectral, Poincare or
embedding theorem is assumed. The uniform all-cut NY supplier remains
separate and is not asserted here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nyCutoffNumerator {m : ℕ} (R : ℕ) (h : Point m) : ℝ :=
  ∑ r ∈ Finset.Ico (11*R) (12*R), ballIndicator r h

def nyCutoff {m : ℕ} (R : ℕ) (h : Point m) : ℝ := nyCutoffNumerator R h/(R : ℝ)

lemma nyCutoffNumerator_nonneg {m : ℕ} (R : ℕ) (h : Point m) : 0 ≤ nyCutoffNumerator R h :=
  Finset.sum_nonneg fun _ _ => ballIndicator_nonneg _ _

lemma nyCutoffNumerator_le {m : ℕ} (R : ℕ) (h : Point m) : nyCutoffNumerator R h ≤ R := by
  have hsub : 12*R-11*R=R := by omega
  calc
    _ ≤ ∑ _r ∈ Finset.Ico (11*R) (12*R), (1 : ℝ) :=
      Finset.sum_le_sum fun r _ => ballIndicator_le_one r h
    _ = _ := by simp [Nat.card_Ico,hsub]

lemma nyCutoff_nonneg {m : ℕ} (R : ℕ) (h : Point m) : 0 ≤ nyCutoff R h :=
  div_nonneg (nyCutoffNumerator_nonneg R h) (Nat.cast_nonneg _)

lemma nyCutoff_le_one {m R : ℕ} (hR : 1 ≤ R) (h : Point m) : nyCutoff R h ≤ 1 := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0<R by omega)
  exact (div_le_one hRp).mpr (nyCutoffNumerator_le R h)

lemma nyCutoff_eq_one {m R : ℕ} (hR : 1 ≤ R) {h : Point m}
    (hh : h ∈ wordBall m (11*R)) : nyCutoff R h=1 := by
  have he : nyCutoffNumerator R h = ∑ _r ∈ Finset.Ico (11*R) (12*R), (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact ballIndicator_eq_one (wordBall_mono (Finset.mem_Ico.mp hr).1 hh)
  have hsub : 12*R-11*R=R := by omega
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0<R by omega)
  simp [nyCutoff,he,Nat.card_Ico,hsub,hRp.ne']

lemma nyCutoff_eq_zero {m R : ℕ} {h : Point m}
    (hh : h ∉ wordBall m (12*R)) : nyCutoff R h=0 := by
  have he : nyCutoffNumerator R h=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply ballIndicator_eq_zero
    exact fun hb => hh (wordBall_mono (Nat.le_of_lt (Finset.mem_Ico.mp hr).2) hb)
  simp [nyCutoff,he]

/-- True global single-edge Lipschitz bound of the actual finite cutoff. -/
theorem nyCutoff_step_abs_le {m R : ℕ} (hR : 1 ≤ R) (h : Point m) (s : Letter m) :
    |nyCutoff R (h*s.value)-nyCutoff R h| ≤ 1/(R : ℝ) := by
  have hstep : nyCutoffNumerator R (h*s.value) ≤ nyCutoffNumerator R h+1 := by
    calc
      _ ≤ ∑ r ∈ Finset.Ico (11*R) (12*R), ballIndicator (r+1) h :=
        Finset.sum_le_sum fun r _ => ballIndicator_step_le s.value (letter_mem_wordBall s) h r
      _ ≤ _ := sum_Ico_succ_le_add_one (by omega) (fun r => ballIndicator r h)
        (ballIndicator_nonneg _ _) (ballIndicator_le_one _ _)
  have hreverse : nyCutoffNumerator R h ≤ nyCutoffNumerator R (h*s.value)+1 := by
    calc
      _ ≤ ∑ r ∈ Finset.Ico (11*R) (12*R), ballIndicator (r+1) (h*s.value) :=
        Finset.sum_le_sum fun r _ => ballIndicator_step_reverse_le s.value (letter_mem_wordBall s) h r
      _ ≤ _ := sum_Ico_succ_le_add_one (by omega) (fun r => ballIndicator r (h*s.value))
        (ballIndicator_nonneg _ _) (ballIndicator_le_one _ _)
  have hb : |nyCutoffNumerator R (h*s.value)-nyCutoffNumerator R h| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0<R by omega)
  simpa only [nyCutoff,←sub_div,abs_div,abs_of_pos hRp] using
    (div_le_div_iff_of_pos_right hRp).mpr hb

def nyLocalized {m : ℕ} (R : ℕ) (F : Point m → E) : Point m →₀ E :=
  Finsupp.onFinset (wordBallFinset m (12*R))
    (fun h => nyCutoff R h • (F h-wordBallMean F (2*R))) (by
      intro h hne
      apply (mem_wordBallFinset h).mpr
      by_contra hh
      apply hne
      simp [nyCutoff_eq_zero hh])

@[simp] lemma nyLocalized_apply {m : ℕ} (R : ℕ) (F : Point m → E) (h : Point m) :
    nyLocalized R F h=nyCutoff R h • (F h-wordBallMean F (2*R)) := rfl

lemma nyLocalized_eq_zero {m R : ℕ} (F : Point m → E) {h : Point m}
    (hh : h ∉ wordBall m (12*R)) : nyLocalized R F h=0 := by
  simp [nyCutoff_eq_zero hh]

/-- Actual source central pairs are retained, with no bound on F. -/
theorem nyLocalized_center_difference {m R k : ℕ} (j : Fin m) (hR : 1 ≤ R)
    (F : Point m → E) {h : Point m} (hh : h ∈ wordBall m R) (hk : k ≤ R^2) :
    nyLocalized R F (h*central m (k : ℤ))-nyLocalized R F h =
      F (h*central m (k : ℤ))-F h := by
  have hb : h*central m (k : ℤ) ∈ wordBall m (11*R) :=
    central_pair_in_inner_ball j hR hh hk
  rw [nyLocalized_apply,nyLocalized_apply,nyCutoff_eq_one hR hb,
    nyCutoff_eq_one hR (wordBall_mono (by omega : R ≤ 11*R) hh)]
  simp only [one_smul]
  abel

lemma nyLocalized_step_decomposition {m : ℕ} (R : ℕ) (F : Point m → E)
    (h : Point m) (s : Letter m) :
    nyLocalized R F (h*s.value)-nyLocalized R F h =
      nyCutoff R (h*s.value) • (F (h*s.value)-F h)+
        (nyCutoff R (h*s.value)-nyCutoff R h) • (F h-wordBallMean F (2*R)) := by
  simp only [nyLocalized_apply,smul_sub,sub_smul]
  abel

lemma nyLocalized_step_norm_le {m R : ℕ} (hR : 1 ≤ R) (F : Point m → E)
    (h : Point m) (s : Letter m) :
    ‖nyLocalized R F (h*s.value)-nyLocalized R F h‖ ≤
      ‖F (h*s.value)-F h‖+(1/(R : ℝ))*‖F h-wordBallMean F (2*R)‖ := by
  have hc : |nyCutoff R (h*s.value)| ≤ 1 := by
    rw [abs_of_nonneg (nyCutoff_nonneg _ _)]
    exact nyCutoff_le_one hR _
  have hd := nyCutoff_step_abs_le hR h s
  calc
    _ ≤ |nyCutoff R (h*s.value)| *‖F (h*s.value)-F h‖+
        |nyCutoff R (h*s.value)-nyCutoff R h| *‖F h-wordBallMean F (2*R)‖ := by
      rw [nyLocalized_step_decomposition]
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le
        (nyCutoff R (h*s.value) • (F (h*s.value)-F h))
        ((nyCutoff R (h*s.value)-nyCutoff R h) • (F h-wordBallMean F (2*R)))
    _ ≤ 1*‖F (h*s.value)-F h‖+(1/(R : ℝ))*‖F h-wordBallMean F (2*R)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    _ = _ := by rw [one_mul]

lemma nyLocalized_step_eq_zero {m R : ℕ} (hR : 1 ≤ R) (F : Point m → E)
    (s : Letter m) {h : Point m} (hh : h ∉ wordBall m (13*R)) :
    nyLocalized R F (h*s.value)-nyLocalized R F h=0 := by
  have hh0 : h ∉ wordBall m (12*R) := fun hb => hh (wordBall_mono (by omega) hb)
  have hhs0 : h*s.value ∉ wordBall m (12*R) := by
    intro hb
    have ht : h ∈ wordBall m (12*R+1) := by
      simpa only [mul_inv_cancel_right] using
        mul_mem_wordBall hb (inv_mem_wordBall (letter_mem_wordBall s))
    exact hh (wordBall_mono (by omega) ht)
  rw [nyLocalized_eq_zero F hhs0,nyLocalized_eq_zero F hh0,sub_self]

def finsuppNormSum {X : Type*} (f : X →₀ E) : ℝ := f.sum (fun _ v => ‖v‖)

def globalHorizontalNormSum {m : ℕ} (U : Point m →₀ E) : ℝ :=
  ∑ s : Letter m, finsuppNormSum (latticeShift s.value U-U)

/-- The finite support sum is the actual whole-group sum of norms. -/
theorem finsuppNormSum_eq_tsum {X : Type*} (f : X →₀ E) :
    finsuppNormSum f=∑' x, ‖f x‖ := by
  classical
  symm
  exact tsum_eq_sum (s := f.support) (fun x hx => by rw [Finsupp.notMem_support_iff.mp hx,norm_zero])

lemma nyLocalized_difference_normSum {m R : ℕ} (hR : 1 ≤ R) (F : Point m → E) (s : Letter m) :
    finsuppNormSum (latticeShift s.value (nyLocalized R F)-nyLocalized R F) =
      ∑ h ∈ wordBallFinset m (13*R), ‖nyLocalized R F (h*s.value)-nyLocalized R F h‖ := by
  classical
  let d := latticeShift s.value (nyLocalized R F)-nyLocalized R F
  have hsub : d.support ⊆ wordBallFinset m (13*R) := by
    intro h hh
    apply (mem_wordBallFinset h).mpr
    by_contra hb
    have hz : d h=0 := by
      simpa only [d,Finsupp.sub_apply,latticeShift_apply] using nyLocalized_step_eq_zero hR F s hb
    exact Finsupp.mem_support_iff.mp hh hz
  change (∑ h ∈ d.support, ‖d h‖) = _
  have he : (∑ h ∈ d.support, ‖d h‖) = ∑ h ∈ wordBallFinset m (13*R), ‖d h‖ := by
    apply Finset.sum_subset hsub
    intro h hh hn
    rw [Finsupp.notMem_support_iff.mp hn,norm_zero]
  simpa only [d,Finsupp.sub_apply,latticeShift_apply] using he

/-- Genuine total horizontal energy bound with the actual varying-edge
sum on B21R, rather than a supremum edge bound times a cardinality. -/
theorem nyLocalized_global_horizontal_le {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 1 ≤ R)
    (F : Point m → E) :
    globalHorizontalNormSum (nyLocalized R F) ≤
      (1+120*(ballRatioConstant : ℝ))*wordHorizontalEnergy F (21*R) := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have hcardN : Fintype.card (Letter m) ≤ 8 := by
    rcases hm with rfl | rfl <;> decide
  have hcard : (Fintype.card (Letter m) : ℝ) ≤ 8 := by exact_mod_cast hcardN
  have hmean := source_mean_poincare hm hR F
  have hE13 := wordHorizontalEnergy_mono F (show 13*R ≤ 21*R by omega)
  have hE17 := wordHorizontalEnergy_mono F (show 17*R ≤ 21*R by omega)
  have hE0 := wordHorizontalEnergy_nonneg F (21*R)
  have hmean0 : (0 : ℝ) ≤ ∑ h ∈ wordBallFinset m (13*R), ‖F h-wordBallMean F (2*R)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmean' : (∑ h ∈ wordBallFinset m (13*R), ‖F h-wordBallMean F (2*R)‖) ≤
      15*(ballRatioConstant : ℝ)*(R : ℝ)*wordHorizontalEnergy F (21*R) :=
    hmean.trans (mul_le_mul_of_nonneg_left hE17 (by positivity))
  have he : (∑ h ∈ wordBallFinset m (13*R), ∑ s : Letter m,
        (‖F (h*s.value)-F h‖+(1/(R : ℝ))*‖F h-wordBallMean F (2*R)‖)) =
      wordHorizontalEnergy F (13*R)+(Fintype.card (Letter m) : ℝ)*(1/(R : ℝ))*
        ∑ h ∈ wordBallFinset m (13*R), ‖F h-wordBallMean F (2*R)‖ := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change wordHorizontalEnergy F (13*R)+_ = _
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    ring
  calc
    _ = ∑ h ∈ wordBallFinset m (13*R), ∑ s : Letter m,
        ‖nyLocalized R F (h*s.value)-nyLocalized R F h‖ := by
      simp only [globalHorizontalNormSum,nyLocalized_difference_normSum hR F]
      rw [Finset.sum_comm]
    _ ≤ ∑ h ∈ wordBallFinset m (13*R), ∑ s : Letter m,
        (‖F (h*s.value)-F h‖+(1/(R : ℝ))*‖F h-wordBallMean F (2*R)‖) :=
      Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => nyLocalized_step_norm_le hR F h s
    _ = _ := he
    _ ≤ wordHorizontalEnergy F (21*R)+8*(1/(R : ℝ))*
        (15*(ballRatioConstant : ℝ)*(R : ℝ)*wordHorizontalEnergy F (21*R)) := by gcongr
    _ = _ := by field_simp [hRp.ne'] <;> ring

/-- Actual source localization exists, with every required central pair
retained and a uniform bound on the genuine total horizontal energy. -/
theorem exists_source_l1_localization {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 1 ≤ R)
    (F : Point m → E) :
    ∃ U : Point m →₀ E,
      (∀ h ∈ wordBall m R, ∀ k : ℕ, k ≤ R^2 →
        U (h*central m (k : ℤ))-U h=F (h*central m (k : ℤ))-F h) ∧
      globalHorizontalNormSum U ≤ (1+120*(ballRatioConstant : ℝ))*wordHorizontalEnergy F (21*R) := by
  have hm0 : 0<m := by rcases hm with rfl | rfl <;> omega
  refine ⟨nyLocalized R F,?_,nyLocalized_global_horizontal_le hm hR F⟩
  intro h hh k hk
  exact nyLocalized_center_difference ⟨0,hm0⟩ hR F hh hk

#print axioms nyCutoff_step_abs_le
#print axioms nyLocalized_center_difference
#print axioms finsuppNormSum_eq_tsum
#print axioms nyLocalized_global_horizontal_le
#print axioms exists_source_l1_localization

end
end RicciVerification.L1Perimeter
