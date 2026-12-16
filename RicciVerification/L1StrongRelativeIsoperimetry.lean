module

public import RicciVerification.L1SobolevLower
public import RicciVerification.L1MinimizerExteriorVolume
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine strong relative isoperimetry for EVERY finite source H5 cut.
The true finite scalar Sobolev theorem is applied to the actual
mean-subtracted cutoff; its global energy is already bounded by the
original varying-edge energy on B21R. Both inside/outside volumes and
all arbitrary centers are actual source word balls. No isoperimetric,
regularity, corona, NY or spectral conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
local instance : Fact (1 ≤ sobolevExponent) := ⟨by
  change (1 : ENNReal) ≤ 6/5
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by simp)]
  norm_num⟩
open RicciVerification.Lattice

/-- Genuine strong relative isoperimetry at the identity, with the
critical dimension-six exponent and the actual varying-edge sum. -/
theorem source_strong_relative_isoperimetry_origin (A : Finset (Point 2))
    {R : ℕ} (hR : 1 ≤ R) :
    (((min (insideCard (wordBallFinset 2 R) A) (outsideCard (wordBallFinset 2 R) A) : ℕ) : ℝ))^5 ≤
      (512*(1+120*(ballRatioConstant : ℝ))*wordHorizontalEnergy (cutIndicator A) (21*R))^6 := by
  let U := nyLocalized R (cutIndicator A)
  have hVal (x : Point 2) (hx : x ∈ wordBallFinset 2 R) :
      U x=cutIndicator A x-wordBallMean (cutIndicator A) (2*R) := by
    change nyLocalized R (cutIndicator A) x=_
    rw [nyLocalized_apply,nyCutoff_eq_one hR
      (wordBall_mono (show R ≤ 11*R by omega) ((mem_wordBallFinset x).mp hx)),one_smul]
  have hLower := finite_cut_oscillation_sobolev_lower A (wordBallFinset 2 R)
    (fun x => U x) (wordBallMean (cutIndicator A) (2*R)) hVal
  have hSob := source_finite_scalar_sobolev U (wordBallFinset 2 R)
  have hLoc := nyLocalized_global_horizontal_le (Or.inr rfl) hR (cutIndicator A)
  have hNorm : ‖finiteSobolevVector (wordBallFinset 2 R) (fun x => U x)‖ ≤
      256*((1+120*(ballRatioConstant : ℝ))*wordHorizontalEnergy (cutIndicator A) (21*R)) :=
    hSob.trans (mul_le_mul_of_nonneg_left hLoc (by norm_num))
  calc
    _ ≤ 64*‖finiteSobolevVector (wordBallFinset 2 R) (fun x => U x)‖^6 := hLower
    _ ≤ 64*(256*((1+120*(ballRatioConstant : ℝ))*wordHorizontalEnergy (cutIndicator A) (21*R)))^6 := by gcongr
    _ = _ := by ring

lemma translated_cut_inside_card (A : Finset (Point 2)) (a : Point 2) (R : ℕ) :
    insideCard (wordBallFinset 2 R) (a⁻¹ • A)=localCutVolume A a R := by
  have hEq : (wordBallFinset 2 R).filter (fun x => x ∈ a⁻¹ • A)=
      (a⁻¹ • A)∩wordBallFinset 2 R := by ext x;simp [and_comm]
  unfold insideCard localCutVolume
  rw [hEq,←Finset.card_smul_finset a ((a⁻¹ • A)∩wordBallFinset 2 R),
    Finset.smul_finset_inter]
  simp only [smul_smul,mul_inv_cancel,one_smul,←leftWordBall_eq_smul]

lemma translated_cut_outside_card (A : Finset (Point 2)) (a : Point 2) (R : ℕ) :
    outsideCard (wordBallFinset 2 R) (a⁻¹ • A)=localOutsideVolume A a R := by
  have hEq : (wordBallFinset 2 R).filter (fun x => x ∉ a⁻¹ • A)=
      wordBallFinset 2 R\(a⁻¹ • A) := by ext x;simp
  unfold outsideCard localOutsideVolume
  rw [hEq,←Finset.card_smul_finset a (wordBallFinset 2 R\(a⁻¹ • A)),
    Finset.smul_finset_sdiff]
  simp only [smul_smul,mul_inv_cancel,one_smul,←leftWordBall_eq_smul]

/-- Genuine strong relative isoperimetry at EVERY source lattice center,
for every finite cut and positive integer radius. Its sole RHS is the
actual local horizontal L1 edge sum; no supremum-edge substitution occurs. -/
theorem source_strong_relative_isoperimetry (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R) :
    (((min (localCutVolume A a R) (localOutsideVolume A a R) : ℕ) : ℝ))^5 ≤
      (512*(1+120*(ballRatioConstant : ℝ))*leftHorizontalEnergy (cutIndicator A) a (21*R))^6 := by
  have hp := source_strong_relative_isoperimetry_origin (a⁻¹ • A) hR
  rw [translated_cut_inside_card,translated_cut_outside_card] at hp
  have hFun : cutIndicator (a⁻¹ • A)=(fun x => cutIndicator A (a*x)) := by
    funext x
    have he := cutIndicator_left_smul A (a⁻¹) (a*x)
    simpa only [inv_mul_cancel_left] using he
  rw [hFun] at hp
  simpa only [leftHorizontalEnergy_eq] using hp

/-- One positive absolute strong-isoperimetry constant works before all
finite cuts, all centers and all positive radii of the actual H5 lattice. -/
theorem exists_source_strong_relative_isoperimetry_constant :
    ∃ C : ℝ, 0<C ∧ ∀ (A : Finset (Point 2)) (a : Point 2) (R : ℕ), 1 ≤ R →
      (((min (localCutVolume A a R) (localOutsideVolume A a R) : ℕ) : ℝ))^5 ≤
        (C*leftHorizontalEnergy (cutIndicator A) a (21*R))^6 := by
  refine ⟨512*(1+120*(ballRatioConstant : ℝ)),by positivity,?_⟩
  intro A a R hR
  exact source_strong_relative_isoperimetry A a hR

#print axioms source_strong_relative_isoperimetry_origin
#print axioms source_strong_relative_isoperimetry
#print axioms exists_source_strong_relative_isoperimetry_constant

end
end RicciVerification.L1Perimeter
