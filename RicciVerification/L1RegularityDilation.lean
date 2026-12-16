module

public import RicciVerification.L1RegularScaleExtension
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine bounded-factor regularity extension on the actual source
word balls. Two constructed finite covers control every actual varying-
edge energy; monotonicity controls both actual volumes and lower surface
bounds. No covering or endpoint regularity conclusion is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev regularityDilate (B : ℕ) : ℕ := (ballRatioConstant^2+28)*B

/-- Actual sixfold word-ball energy is covered by a uniformly bounded
number of actual original-radius energies, for arbitrary normed maps. -/
theorem exists_sixfold_local_energy_cover {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 2 ≤ R)
    {E : Type*} [NormedAddCommGroup E] (F : Point m → E) (a : Point m) :
    ∃ S : Finset (Point m), S.card ≤ ballRatioConstant ∧
      leftHorizontalEnergy F a (6*R) ≤ ∑ s ∈ S, leftHorizontalEnergy F (a*s) R := by
  let k := R/2
  have hk : 1 ≤ k := by dsimp [k];omega
  have hLarge : 6*R ≤ 20*k := by dsimp [k];omega
  have hSmall : 2*k ≤ R := by dsimp [k];omega
  obtain ⟨S,hS,hCard,hSep,hNet⟩ := exists_uniform_word_ball_net hm hk
  have hCover (x : Point m) (hx : x ∈ leftWordBall a (6*R)) :
      ∃ s ∈ S, x ∈ leftWordBall (a*s) R := by
    have hx0 := wordBall_mono hLarge ((mem_leftWordBall a x).mp hx)
    obtain ⟨s,hs,hxs⟩ := hNet (a⁻¹*x) hx0
    refine ⟨s,hs,(mem_leftWordBall (a*s) x).mpr ?_⟩
    simpa only [mul_inv_rev,mul_assoc] using wordBall_mono hSmall hxs
  refine ⟨S,hCard,?_⟩
  exact finite_cover_nonnegative_sum (leftWordBall a (6*R)) S
    (fun s => leftWordBall (a*s) R)
    (fun x => ∑ t : Letter m, ‖F (x*t.value)-F x‖)
    (fun x => Finset.sum_nonneg fun t _ => norm_nonneg _) hCover

/-- The actual constructed sixfold cover yields a true energy upper bound. -/
theorem local_energy_sixfold_upper {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 2 ≤ R)
    {E : Type*} [NormedAddCommGroup E] (F : Point m → E) (a : Point m) {L : ℝ}
    (hL : 0 ≤ L) (hPrior : ∀ c : Point m, leftHorizontalEnergy F c R ≤ L) :
    leftHorizontalEnergy F a (6*R) ≤ (ballRatioConstant : ℝ)*L := by
  obtain ⟨S,hCard,hE⟩ := exists_sixfold_local_energy_cover hm hR F a
  have hCardR : (S.card : ℝ) ≤ ballRatioConstant := by exact_mod_cast hCard
  calc
    _ ≤ ∑ s ∈ S, leftHorizontalEnergy F (a*s) R := hE
    _ ≤ ∑ _s ∈ S, L := Finset.sum_le_sum fun s _ => hPrior (a*s)
    _ = (S.card : ℝ)*L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardR hL

/-- Two genuine covers give a uniform actual radius36R energy bound. -/
theorem local_energy_thirtySix_upper {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 2 ≤ R)
    {E : Type*} [NormedAddCommGroup E] (F : Point m → E) (a : Point m) {L : ℝ}
    (hL : 0 ≤ L) (hPrior : ∀ c : Point m, leftHorizontalEnergy F c R ≤ L) :
    leftHorizontalEnergy F a (36*R) ≤ (ballRatioConstant : ℝ)^2*L := by
  have hNext (c : Point m) := local_energy_sixfold_upper hm hR F c hL hPrior
  have h := local_energy_sixfold_upper hm (R := 6*R) (by omega) F a
    (L := (ballRatioConstant : ℝ)*L) (by positivity) hNext
  simpa only [show 6*(6*R)=36*R by ring, pow_two,mul_assoc] using h

/-- All four TRUE regularity inequalities extend through radius28R with
one uniform coefficient increase; the cut and every center are arbitrary. -/
theorem sourceRegularThrough_dilate_twentyEight (A : Finset (Point 2)) {B R : ℕ}
    (hR : 2 ≤ R) (h : SourceRegularThrough A B R) :
    SourceRegularThrough A (regularityDilate B) (28*R) := by
  let D := regularityDilate B
  have hD28 : 28*B ≤ D := Nat.mul_le_mul_right B (show 28 ≤ ballRatioConstant^2+28 by omega)
  have hBD : B ≤ D := by omega
  have hOld := sourceRegularThrough_const_mono h hBD
  have hDpow : (28*(B : ℝ))^5 ≤ (D : ℝ)^5 := by exact_mod_cast Nat.pow_le_pow_left hD28 5
  have hCpos : 1 ≤ ballRatioConstant^2+28 := by omega
  have hCpow : ballRatioConstant^2 ≤ (ballRatioConstant^2+28)^5 :=
    (show ballRatioConstant^2 ≤ ballRatioConstant^2+28 by omega).trans
      (le_self_pow₀ hCpos (by decide))
  have hCoefNat : ballRatioConstant^2*B^5 ≤ D^5 := by
    calc
      _ ≤ (ballRatioConstant^2+28)^5*B^5 := Nat.mul_le_mul_right _ hCpow
      _ = _ := by dsimp [D,regularityDilate];ring
  have hCoef : (ballRatioConstant : ℝ)^2*(B : ℝ)^5 ≤ (D : ℝ)^5 := by exact_mod_cast hCoefNat
  have hWholeUpper (a : Point 2) : leftHorizontalEnergy (cutIndicator A) a (36*R) ≤
      (ballRatioConstant : ℝ)^2*((B : ℝ)^5*(R : ℝ)^5) :=
    local_energy_thirtySix_upper (Or.inr rfl) hR (cutIndicator A) a (by positivity)
      (fun c => h.2.2.1 c R (by omega) le_rfl)
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrR
    by_cases hPrev : r ≤ R
    · exact hOld.1 a ha r hr hPrev
    · have hRr : R ≤ r := by omega
      have hVol := h.1 a ha R (by omega) le_rfl
      have hVolMono := localCutVolume_monotone A a hRr
      calc
        r^6 ≤ (28*R)^6 := Nat.pow_le_pow_left hrR 6
        _ = 28^6*R^6 := by ring
        _ ≤ 28^6*(B^6*localCutVolume A a R) := Nat.mul_le_mul_left _ hVol
        _ ≤ 28^6*(B^6*localCutVolume A a r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVolMono)
        _ = (28*B)^6*localCutVolume A a r := by ring
        _ ≤ D^6*localCutVolume A a r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD28 6)
  · intro a ha r hr hrR
    by_cases hPrev : r ≤ R
    · exact hOld.2.1 a ha r hr hPrev
    · have hRr : R ≤ r := by omega
      have hVol := h.2.1 a ha R (by omega) le_rfl
      have hVolMono := localOutsideVolume_monotone A a hRr
      calc
        r^6 ≤ (28*R)^6 := Nat.pow_le_pow_left hrR 6
        _ = 28^6*R^6 := by ring
        _ ≤ 28^6*(B^6*localOutsideVolume A a R) := Nat.mul_le_mul_left _ hVol
        _ ≤ 28^6*(B^6*localOutsideVolume A a r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVolMono)
        _ = (28*B)^6*localOutsideVolume A a r := by ring
        _ ≤ D^6*localOutsideVolume A a r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD28 6)
  · intro a r hr hrR
    by_cases hPrev : r ≤ R
    · exact hOld.2.2.1 a r hr hPrev
    · have hRr : (R : ℝ) ≤ r := by exact_mod_cast (show R ≤ r by omega)
      calc
        _ ≤ leftHorizontalEnergy (cutIndicator A) a (36*R) := leftHorizontalEnergy_mono _ _ (by omega)
        _ ≤ (ballRatioConstant : ℝ)^2*((B : ℝ)^5*(R : ℝ)^5) := hWholeUpper a
        _ ≤ (ballRatioConstant : ℝ)^2*((B : ℝ)^5*(r : ℝ)^5) := by gcongr
        _ = ((ballRatioConstant : ℝ)^2*(B : ℝ)^5)*(r : ℝ)^5 := by ring
        _ ≤ (D : ℝ)^5*(r : ℝ)^5 := mul_le_mul_of_nonneg_right hCoef (by positivity)
  · intro a s ha has r hr hrR
    by_cases hPrev : r ≤ R
    · exact hOld.2.2.2 a s ha has r hr hPrev
    · have hRr : R ≤ r := by omega
      have hrReal : (r : ℝ) ≤ 28*(R : ℝ) := by exact_mod_cast hrR
      have hLow := h.2.2.2 a s ha has R (by omega) le_rfl
      have hEMono := leftHorizontalEnergy_mono (cutIndicator A) a hRr
      have hE0 := leftHorizontalEnergy_nonneg (cutIndicator A) a r
      calc
        (r : ℝ)^5 ≤ (28*(R : ℝ))^5 := by gcongr
        _ = 28^5*(R : ℝ)^5 := by ring
        _ ≤ 28^5*((B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R) :=
          mul_le_mul_of_nonneg_left hLow (by norm_num)
        _ ≤ 28^5*((B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a r) := by gcongr
        _ = (28*(B : ℝ))^5*leftHorizontalEnergy (cutIndicator A) a r := by ring
        _ ≤ (D : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a r := mul_le_mul_of_nonneg_right hDpow hE0

#print axioms exists_sixfold_local_energy_cover
#print axioms local_energy_sixfold_upper
#print axioms local_energy_thirtySix_upper
#print axioms sourceRegularThrough_dilate_twentyEight

end
end RicciVerification.L1Perimeter
