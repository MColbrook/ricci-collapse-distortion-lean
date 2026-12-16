module

public import RicciVerification.CompactMeridianEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous lower bounds for the actual four meridian derivative
expressions. These remain scalar identities and inequalities until the
independent geometric Ricci identification is supplied. -/

@[expose] public section
namespace RicciVerification.Compact
noncomputable section

theorem meridianExpressions_lower {S s m p : ℝ} (hS : 16 ≤ S)
    (hr : 0 < meridianRadius S s) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    1/(2*S^2) ≤ meridianRadialExpression m p S s ∧
    1/(2*S^2) ≤ meridianSphericalExpression m p S s ∧
    1/(2*S^2) ≤ meridianHorizontalExpression m p S s ∧
    1/(2*S^2) ≤ meridianCentralExpression m p S s := by
  have hs : 0 < S := by linarith
  have ht0 : 0 ≤ (Real.cos (θ S s))^2 := sq_nonneg _
  have ht1 : (Real.cos (θ S s))^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ S s), sq_nonneg (Real.sin (θ S s))]
  have hrS : meridianRadius S s ≤ S := by
    simpa only [meridianRadius, mul_one] using
      mul_le_mul_of_nonneg_left (Real.sin_le_one (θ S s)) hs.le
  rw [meridianRadialExpression_eq hs.ne', meridianSphericalExpression_eq hs.ne',
    meridianHorizontalExpression_eq hs.ne', meridianCentralExpression_eq hs.ne']
  exact ⟨sineRadialEntry_lower hS hr (by linarith) hm2 hp ht0,
    sineSphericalEntry_lower hs hr (by linarith) (by linarith) ht0 ht1,
    sineHorizontalEntry_lower hS hr hrS hm1 hm2 hp ht0,
    sineCentralEntry_lower hS hr hm1 hm2 hp ht0⟩

#print axioms meridianExpressions_lower

end
end RicciVerification.Compact
