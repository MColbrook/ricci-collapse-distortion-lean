module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Elementary actual zero-mean pairing estimate on one finite-measure
set. It is proved from Bochner integral linearity and the actual
oscillation of f, and will be instantiated with genuine source cells.
No cross-scale, graph, or Poincare conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set MeasureTheory
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Genuine cancellation costs the actual oscillation times the actual
cell size times its actual measure. The reference point is in the set. -/
theorem zeroMean_pairing_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : Set X} (hT : μ T < ∞) {f g : X → ℝ} (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) {B D O : ℝ} (hO : 0 ≤ O)
    (hf_bound : ∀ q, |f q| ≤ B) (hg_bound : ∀ q, |g q| ≤ D)
    (hgs : Function.support g ⊆ T) (hmean : (∫ q in T, g q ∂μ) = 0)
    (hosc : ∀ q ∈ T, ∀ q' ∈ T, |f q-f q'| ≤ O)
    (q0 : X) (hq0 : q0 ∈ T) :
    |∫ q, f q*g q ∂μ| ≤ (O*D)*(μ T).toReal := by
  have hfg : Integrable (fun q => f q*g q) μ :=
    hg.bdd_mul hf (Filter.Eventually.of_forall (fun q => by
      simpa only [Real.norm_eq_abs] using hf_bound q))
  have hcg : Integrable (fun q => f q0*g q) μ := hg.const_mul (f q0)
  have he : (fun q => (f q-f q0)*g q) = (fun q => f q*g q)-(fun q => f q0*g q) := by
    funext q
    simp only [Pi.sub_apply]
    ring
  have hzero (q : X) (hq : q ∉ T) : g q = 0 := by
    by_contra hn
    exact hq (hgs hn)
  have heT : (∫ q in T, f q*g q ∂μ) = (∫ q, f q*g q ∂μ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by rw [hzero q hq,mul_zero])
  have hcancel : (∫ q in T, (f q-f q0)*g q ∂μ) = (∫ q, f q*g q ∂μ) := by
    rw [he]
    change (∫ q in T, f q*g q-f q0*g q ∂μ) = _
    rw [integral_sub hfg.integrableOn hcg.integrableOn,integral_const_mul,hmean,mul_zero,sub_zero,heT]
  have hh := norm_setIntegral_le_of_norm_le_const (f := fun q => (f q-f q0)*g q) hT (fun q hq => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hosc q hq q0 hq0) (hg_bound q) (abs_nonneg _) hO)
  rw [hcancel,Real.norm_eq_abs] at hh
  exact hh

#print axioms zeroMean_pairing_bound

end
end RicciVerification.L1Endpoint
