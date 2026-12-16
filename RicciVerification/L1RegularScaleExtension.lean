module

public import RicciVerification.L1CutRegularScales
public import RicciVerification.L1WordEnergyCover
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine one-scale regularity extension and first-bad-scale endpoint
control for arbitrary finite source H5 cuts. Actual finite word-ball
covers give the surface upper estimate; true volume/energy monotonicity
gives all lower estimates. Constants preserve the dimension-six/five
relation. No endpoint regularity or corona conclusion is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

abbrev regularityBoost (B : ℕ) : ℕ := (ballRatioConstant+2)*B

lemma leftHorizontalEnergy_nonneg {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (R : ℕ) : 0 ≤ leftHorizontalEnergy F a R :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun s _ => norm_nonneg _

/-- Increasing the actual numerical regularity parameter weakens every
explicit inequality and preserves every domain and center condition. -/
theorem sourceRegularThrough_const_mono {A : Finset (Point 2)} {B D R : ℕ}
    (h : SourceRegularThrough A B R) (hBD : B ≤ D) : SourceRegularThrough A D R := by
  have hPow : (B : ℝ)^5 ≤ (D : ℝ)^5 := by exact_mod_cast Nat.pow_le_pow_left hBD 5
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrR
    exact (h.1 a ha r hr hrR).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBD 6))
  · intro a ha r hr hrR
    exact (h.2.1 a ha r hr hrR).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBD 6))
  · intro a r hr hrR
    exact (h.2.2.1 a r hr hrR).trans (mul_le_mul_of_nonneg_right hPow (by positivity))
  · intro a s ha has r hr hrR
    exact (h.2.2.2 a s ha has r hr hrR).trans
      (mul_le_mul_of_nonneg_right hPow (leftHorizontalEnergy_nonneg _ _ _))

/-- Genuine regularity extension from R-1 through R, with one explicit
uniform coefficient increase. Actual maximal finite nets discharge the
only covering estimate; the cut itself is arbitrary. -/
theorem sourceRegularThrough_extend_one (A : Finset (Point 2)) {B R : ℕ} (hR : 3 ≤ R)
    (h : SourceRegularThrough A B (R-1)) : SourceRegularThrough A (regularityBoost B) R := by
  let D := regularityBoost B
  have hD2 : 2*B ≤ D := Nat.mul_le_mul_right B (show 2 ≤ ballRatioConstant+2 by omega)
  have hBD : B ≤ D := by omega
  have hOld := sourceRegularThrough_const_mono h hBD
  have hRstep : R ≤ 2*(R-1) := by omega
  have hRstepReal : (R : ℝ) ≤ 2*((R-1 : ℕ) : ℝ) := by exact_mod_cast hRstep
  have hMonoR : R-1 ≤ R := Nat.sub_le _ _
  have hRminus : ((R-1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hMonoR
  have hDpow : (2*(B : ℝ))^5 ≤ (D : ℝ)^5 := by exact_mod_cast Nat.pow_le_pow_left hD2 5
  have hCpow : ballRatioConstant ≤ (ballRatioConstant+2)^5 :=
    (show ballRatioConstant ≤ ballRatioConstant+2 by omega).trans (le_self_pow₀ (by omega) (by decide))
  have hCoefNat : ballRatioConstant*B^5 ≤ D^5 := by
    calc
      _ ≤ (ballRatioConstant+2)^5*B^5 := Nat.mul_le_mul_right _ hCpow
      _ = _ := by dsimp [D,regularityBoost];ring
  have hCoef : (ballRatioConstant : ℝ)*(B : ℝ)^5 ≤ (D : ℝ)^5 := by exact_mod_cast hCoefNat
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrR
    by_cases hPrev : r ≤ R-1
    · exact hOld.1 a ha r hr hPrev
    · have he : r=R := by omega
      subst r
      have hVol := h.1 a ha (R-1) (by omega) le_rfl
      have hVolMono := localCutVolume_monotone A a hMonoR
      calc
        R^6 ≤ (2*(R-1))^6 := Nat.pow_le_pow_left hRstep 6
        _ = 64*(R-1)^6 := by ring
        _ ≤ 64*(B^6*localCutVolume A a (R-1)) := Nat.mul_le_mul_left _ hVol
        _ ≤ 64*(B^6*localCutVolume A a R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVolMono)
        _ = (2*B)^6*localCutVolume A a R := by ring
        _ ≤ D^6*localCutVolume A a R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD2 6)
  · intro a ha r hr hrR
    by_cases hPrev : r ≤ R-1
    · exact hOld.2.1 a ha r hr hPrev
    · have he : r=R := by omega
      subst r
      have hVol := h.2.1 a ha (R-1) (by omega) le_rfl
      have hVolMono := localOutsideVolume_monotone A a hMonoR
      calc
        R^6 ≤ (2*(R-1))^6 := Nat.pow_le_pow_left hRstep 6
        _ = 64*(R-1)^6 := by ring
        _ ≤ 64*(B^6*localOutsideVolume A a (R-1)) := Nat.mul_le_mul_left _ hVol
        _ ≤ 64*(B^6*localOutsideVolume A a R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVolMono)
        _ = (2*B)^6*localOutsideVolume A a R := by ring
        _ ≤ D^6*localOutsideVolume A a R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD2 6)
  · intro a r hr hrR
    by_cases hPrev : r ≤ R-1
    · exact hOld.2.2.1 a r hr hPrev
    · have he : r=R := by omega
      subst r
      have hE := local_energy_one_step_upper (Or.inr rfl) hR (cutIndicator A) a
        (L := (B : ℝ)^5*((R-1 : ℕ) : ℝ)^5) (by positivity)
        (fun c => h.2.2.1 c (R-1) (by omega) le_rfl)
      calc
        _ ≤ (ballRatioConstant : ℝ)*((B : ℝ)^5*((R-1 : ℕ) : ℝ)^5) := hE
        _ ≤ (ballRatioConstant : ℝ)*((B : ℝ)^5*(R : ℝ)^5) := by gcongr
        _ = ((ballRatioConstant : ℝ)*(B : ℝ)^5)*(R : ℝ)^5 := by ring
        _ ≤ (D : ℝ)^5*(R : ℝ)^5 := mul_le_mul_of_nonneg_right hCoef (by positivity)
  · intro a s ha has r hr hrR
    by_cases hPrev : r ≤ R-1
    · exact hOld.2.2.2 a s ha has r hr hPrev
    · have he : r=R := by omega
      subst r
      have hLow := h.2.2.2 a s ha has (R-1) (by omega) le_rfl
      have hEMono := leftHorizontalEnergy_mono (cutIndicator A) a hMonoR
      have hE0 := leftHorizontalEnergy_nonneg (cutIndicator A) a R
      calc
        (R : ℝ)^5 ≤ (2*((R-1 : ℕ) : ℝ))^5 := by gcongr
        _ = 32*((R-1 : ℕ) : ℝ)^5 := by ring
        _ ≤ 32*((B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a (R-1)) :=
          mul_le_mul_of_nonneg_left hLow (by norm_num)
        _ ≤ 32*((B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R) := by gcongr
        _ = (2*(B : ℝ))^5*leftHorizontalEnergy (cutIndicator A) a R := by ring
        _ ≤ (D : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a R := mul_le_mul_of_nonneg_right hDpow hE0

/-- Every nonempty finite cut has a true first bad scale whose endpoint
is itself genuinely regular after one fixed coefficient increase. This
constructs the scale and discharges all regularity/covering conclusions. -/
theorem exists_source_first_bad_regular_endpoint (A : Finset (Point 2)) (hA : A.Nonempty)
    {B : ℕ} (hB : 8 ≤ B) :
    ∃ R : ℕ, B<R ∧ SourceRegularThrough A B (R-1) ∧ ¬SourceRegularThrough A B R ∧
      SourceRegularThrough A (regularityBoost B) R := by
  obtain ⟨R,hR,hPrior,hBad⟩ := exists_source_first_bad_scale A hA hB
  exact ⟨R,hR,hPrior,hBad,sourceRegularThrough_extend_one A (by omega) hPrior⟩

#print axioms sourceRegularThrough_const_mono
#print axioms sourceRegularThrough_extend_one
#print axioms exists_source_first_bad_regular_endpoint

end
end RicciVerification.L1Perimeter
