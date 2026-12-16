/-
Reuse: Tau Ceti contributors, integral_rpow_mul_rpow_le in
TauCeti/MeasureTheory/Integral/MeanInequalities.lean, exact pinned revision
c7c4564a2d2b8569c6b0b754ab2de02515355909, Apache-2.0.
-/
module

public import RicciVerification.BanachScalarWeighted
public import TauCeti.MeasureTheory.Integral.MeanInequalities

/-! Genuine weighted Holder input for the sharp quadratic Ls modulus.
No scalar convexity, integrability of a singular weight, or norm inequality
is assumed: the weight is dominated by the actual integrable R^s. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory
namespace RicciVerification.BanachVertical
noncomputable section

def quadraticWeight (s D R : ℝ) : ℝ := D^2*R^(s-2)

lemma quadraticWeight_nonneg (s D : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ quadraticWeight s D R := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hR _)

/-- The singular quadratic weight is controlled by the original s-power. -/
lemma quadraticWeight_le_power {s D R : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hDR : D ≤ R) : quadraticWeight s D R ≤ R^s := by
  have hR0 : 0 ≤ R := hD.trans hDR
  by_cases hz : R = 0
  · have hDz : D = 0 := by linarith
    simp [quadraticWeight,hz,hDz,Real.zero_rpow hs.ne']
  have hR : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hz)
  have hsq := pow_le_pow_left₀ hD hDR 2
  have hp := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hR0 (s-2))
  have he : R^2*R^(s-2) = R^s := by
    rw [← Real.rpow_natCast,← Real.rpow_add hR]
    congr 1
    ring
  exact hp.trans_eq he

lemma quadraticWeight_factor {s D R : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hDR : D ≤ R) :
    (quadraticWeight s D R)^(s/2) * (R^s)^(1-s/2) = D^s := by
  have hR0 : 0 ≤ R := hD.trans hDR
  by_cases hz : R = 0
  · have hDz : D = 0 := by linarith
    simp [quadraticWeight,hz,hDz,Real.zero_rpow hs.ne',Real.zero_rpow (show s/2 ≠ 0 by linarith)]
  have hR : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hz)
  unfold quadraticWeight
  rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hR0 _),← Real.rpow_natCast,
    ← Real.rpow_mul hD,← Real.rpow_mul hR0,← Real.rpow_mul hR0,mul_assoc,
    ← Real.rpow_add hR]
  norm_num only [Nat.cast_ofNat]
  have h1 : (2 : ℝ)*(s/2) = s := by ring
  have h0 : (s-2)*(s/2)+s*(1-s/2) = 0 := by ring
  rw [h1,h0,Real.rpow_zero,mul_one]

/-- Exact real Holder conversion, including the zero-weight case, on an
arbitrary underlying measure space. Every hypothesis is actual scalar
measurability, integrability or a pointwise domain inequality. -/
theorem quadratic_holder_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) {D R : α → ℝ}
    (hD : ∀ x, 0 ≤ D x) (hDR : ∀ x, D x ≤ R x)
    (hDm : AEStronglyMeasurable D μ) (hRm : AEStronglyMeasurable R μ)
    (hRp : Integrable (fun x => (R x)^s) μ) :
    (∫ x, (D x)^s ∂μ)^(2/s) ≤
      (∫ x, quadraticWeight s (D x) (R x) ∂μ) *
        (∫ x, (R x)^s ∂μ)^((2-s)/s) := by
  have hs0 : 0 < s := by linarith
  have hR0 (x : α) : 0 ≤ R x := (hD x).trans (hDR x)
  let W : α → ℝ := fun x => quadraticWeight s (D x) (R x)
  have hW0 (x : α) : 0 ≤ W x := quadraticWeight_nonneg s (D x) (hR0 x)
  have hWm : AEStronglyMeasurable W μ := by
    exact ((hDm.aemeasurable.pow_const (2 : ℕ)).mul
      (hRm.aemeasurable.pow_const (s-2))).aestronglyMeasurable
  have hWi : Integrable W μ := hRp.mono_nonneg hWm
    (Filter.Eventually.of_forall hW0)
    (Filter.Eventually.of_forall fun x => quadraticWeight_le_power hs0 (hD x) (hDR x))
  have hRp0 (x : α) : 0 ≤ (R x)^s := Real.rpow_nonneg (hR0 x) s
  have hH := TauCeti.integral_rpow_mul_rpow_le
    (Filter.Eventually.of_forall hW0) (Filter.Eventually.of_forall hRp0) hWi hRp
    (show 0 ≤ s/2 by linarith) (show 0 ≤ 1-s/2 by linarith) (by ring : s/2+(1-s/2)=1)
  have hfactor : (fun x => (W x)^(s/2)*((R x)^s)^(1-s/2)) = (fun x => (D x)^s) :=
    funext fun x => quadraticWeight_factor hs0 (hD x) (hDR x)
  rw [hfactor] at hH
  have hIntW : 0 ≤ ∫ x, W x ∂μ := integral_nonneg hW0
  have hIntR : 0 ≤ ∫ x, (R x)^s ∂μ := integral_nonneg hRp0
  have hp := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hD x) s) hH
    (show 0 ≤ 2/s by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hIntW _) (Real.rpow_nonneg hIntR _),
    ← Real.rpow_mul hIntW,← Real.rpow_mul hIntR] at hp
  have he1 : (s/2)*(2/s) = 1 := by field_simp
  have he2 : (1-s/2)*(2/s) = (2-s)/s := by ring
  rw [he1,he2,Real.rpow_one] at hp
  exact hp

#print axioms quadraticWeight_le_power
#print axioms quadraticWeight_factor
#print axioms quadratic_holder_integral

end
end RicciVerification.BanachVertical
