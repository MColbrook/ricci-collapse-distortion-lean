module

public import RicciVerification.HopfBlowupDifferential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Genuine pullback differential of the source Hopf sphere chart. -/
@[expose] public section
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section

def normalizedAffine {m : ℕ} (κ : ℝ) (w : Horizontal m) : Compact.HopfAmbient m :=
  (denominator κ w)⁻¹ • affineVector κ w

 theorem normalizedAffine_differentiableAt {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w : Horizontal m) : DifferentiableAt ℝ (normalizedAffine κ) w := by
  have hc : ContDiff ℝ ∞ (normalizedAffine (m := m) κ) :=
    ((contDiff_denominator hκ).inv (fun v => (denominator_pos hκ v).ne')).smul
      (contDiff_affineVector m κ)
  exact hc.differentiable (by simp) w

 theorem normalizedAffine_fderiv_apply {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    fderiv ℝ (normalizedAffine κ) w v =
      (denominator κ w)⁻¹ • horizontalLift κ v -
      (κ * inner ℝ w v / (denominator κ w)^3) • affineVector κ w := by
  have hd := hasFDerivAt_denominator hκ w
  have hi := (hasDerivAt_inv (denominator_pos hκ w).ne').comp_hasFDerivAt w hd
  have h := hi.smul (hasFDerivAt_affineVector κ w)
  change HasFDerivAt (normalizedAffine (m := m) κ) _ w at h
  rw [h.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul]
  change (denominator κ w)⁻¹ • horizontalLift κ v +
    ((-(denominator κ w ^ 2)⁻¹) * (κ / denominator κ w * inner ℝ w v)) • affineVector κ w = _
  have he : (-(denominator κ w ^ 2)⁻¹) * (κ / denominator κ w * inner ℝ w v) =
      -(κ * inner ℝ w v / (denominator κ w)^3) := by
    field_simp [(denominator_pos hκ w).ne']
    <;> ring
  rw [he, neg_smul, sub_eq_add_neg]

 theorem ambientMap_fderiv_apply {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Coordinates m) :
    fderiv ℝ (ambientMap κ) q v =
      phase κ q.2 • ((denominator κ q.1)⁻¹ • horizontalLift κ v.1 -
        (κ * inner ℝ q.1 v.1 / (denominator κ q.1)^3) • affineVector κ q.1) +
      (((2*κ*v.2 : ℝ) : ℂ) * Complex.I) • ambientMap κ q := by
  have hp := (hasDerivAt_phase κ q.2).hasFDerivAt.comp q hasFDerivAt_snd
  have hn := (normalizedAffine_differentiableAt hκ q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h := hp.smul hn
  change HasFDerivAt (ambientMap (m := m) κ) _ q at h
  rw [h.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, normalizedAffine_fderiv_apply hκ]
  congr 1
  rw [ambientMap, ← smul_assoc]
  congr 1
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

#print axioms normalizedAffine_fderiv_apply
#print axioms ambientMap_fderiv_apply

end
end RicciVerification.HopfBlowup
