module

public import RicciVerification.CompactMeridianDerivatives
public import RicciVerification.CompactRicciScalarBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact identification of the four scalar sine-meridian expressions with
actual derivatives of the constructed compact warps. These are calculus
identities; the independent geometric calculation must still identify the
actual Ricci tensor with these normalized entries. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section

private theorem hF (t : ℝ) : HasDerivAt paperF (deriv paperF t) t :=
  (paperF_hasDerivAt t).differentiableAt.hasDerivAt
private theorem hF2 (t : ℝ) : HasDerivAt (deriv paperF) (deriv (deriv paperF) t) t :=
  (paperF_deriv_hasDerivAt t).differentiableAt.hasDerivAt
private theorem hA (t : ℝ) : HasDerivAt paperA (deriv paperA t) t :=
  (paperA_hasDerivAt t).differentiableAt.hasDerivAt
private theorem hA2 (t : ℝ) : HasDerivAt (deriv paperA) (deriv (deriv paperA) t) t :=
  (paperA_deriv_hasDerivAt t).differentiableAt.hasDerivAt
private theorem hC (S t : ℝ) : HasDerivAt (cappedB S) (deriv (cappedB S) t) t :=
  (cappedB_hasDerivAt S t).differentiableAt.hasDerivAt
private theorem hC2 (S t : ℝ) :
    HasDerivAt (deriv (cappedB S)) (deriv (deriv (cappedB S)) t) t := by
  rw [show deriv (cappedB S) = deriv paperB from funext (cappedB_deriv S)]
  exact (paperB_deriv_hasDerivAt t).differentiableAt.hasDerivAt

theorem meridianWarp_logDerivative {w : ℝ → ℝ} {S : ℝ} (hS : S ≠ 0)
    (hw : ∀ t, HasDerivAt w (deriv w t) t) (s : ℝ) :
    deriv (meridianWarp w S) s / meridianWarp w S s =
      Real.cos (θ S s) * (deriv w (meridianRadius S s) / w (meridianRadius S s)) := by
  rw [meridianWarp_deriv hS hw]
  unfold meridianWarp
  ring

def meridianRadialExpression (m p S s : ℝ) : ℝ :=
  -p * (deriv (deriv (meridianWarp paperF S)) s / meridianWarp paperF S s) -
    2*m * (deriv (deriv (meridianWarp paperA S)) s / meridianWarp paperA S s) -
      deriv (deriv (meridianWarp (cappedB S) S)) s / meridianWarp (cappedB S) S s

def meridianSphericalExpression (m p S s : ℝ) : ℝ :=
  (p-1) * (1-(deriv (meridianWarp paperF S) s)^2) / (meridianWarp paperF S s)^2 -
    deriv (deriv (meridianWarp paperF S)) s / meridianWarp paperF S s -
      (2*m*(deriv (meridianWarp paperA S) s / meridianWarp paperA S s) +
        deriv (meridianWarp (cappedB S) S) s / meridianWarp (cappedB S) S s) *
          (deriv (meridianWarp paperF S) s / meridianWarp paperF S s)

def meridianHorizontalExpression (m p S s : ℝ) : ℝ :=
  2*(m+1)*κ S / (meridianWarp paperA S s)^2 -
    (meridianWarp (cappedB S) S s)^2 / (2*(meridianWarp paperA S s)^4) -
      deriv (deriv (meridianWarp paperA S)) s / meridianWarp paperA S s -
      (2*m-1)*(deriv (meridianWarp paperA S) s / meridianWarp paperA S s)^2 -
      (deriv (meridianWarp (cappedB S) S) s / meridianWarp (cappedB S) S s) *
        (deriv (meridianWarp paperA S) s / meridianWarp paperA S s) -
      p*(deriv (meridianWarp paperF S) s / meridianWarp paperF S s) *
        (deriv (meridianWarp paperA S) s / meridianWarp paperA S s)

def meridianCentralExpression (m p S s : ℝ) : ℝ :=
  m*(meridianWarp (cappedB S) S s)^2 / (2*(meridianWarp paperA S s)^4) -
    deriv (deriv (meridianWarp (cappedB S) S)) s / meridianWarp (cappedB S) S s -
      (p*(deriv (meridianWarp paperF S) s / meridianWarp paperF S s) +
        2*m*(deriv (meridianWarp paperA S) s / meridianWarp paperA S s)) *
          (deriv (meridianWarp (cappedB S) S) s / meridianWarp (cappedB S) S s)

theorem meridianRadialExpression_eq {S : ℝ} (hS : S ≠ 0) (m p s : ℝ) :
    meridianRadialExpression m p S s =
      sineRadialEntry m p S (meridianRadius S s) ((Real.cos (θ S s))^2) := by
  unfold meridianRadialExpression
  rw [meridianWarp_secondDeriv_ratio hS hF hF2,
    meridianWarp_secondDeriv_ratio hS hA hA2,
    meridianWarp_secondDeriv_ratio hS (hC S) (hC2 S)]
  unfold sineRadialEntry cappedRadialDerivativeExpression cappedMeanCurvature
  ring

theorem meridianSphericalExpression_eq {S : ℝ} (hS : S ≠ 0) (m p s : ℝ) :
    meridianSphericalExpression m p S s =
      sineSphericalEntry m p S (meridianRadius S s) ((Real.cos (θ S s))^2) := by
  unfold meridianSphericalExpression
  rw [meridianWarp_secondDeriv_ratio hS hF hF2,
    meridianWarp_logDerivative hS hA,
    meridianWarp_logDerivative hS (hC S),
    meridianWarp_logDerivative hS hF, meridianWarp_deriv hS hF]
  unfold sineSphericalEntry cappedSphericalExpression meridianWarp
  ring

theorem meridianHorizontalExpression_eq {S : ℝ} (hS : S ≠ 0) (m p s : ℝ) :
    meridianHorizontalExpression m p S s =
      sineHorizontalEntry m p S (meridianRadius S s) ((Real.cos (θ S s))^2) := by
  unfold meridianHorizontalExpression
  rw [meridianWarp_secondDeriv_ratio hS hA hA2,
    meridianWarp_logDerivative hS hA,
    meridianWarp_logDerivative hS (hC S), meridianWarp_logDerivative hS hF]
  unfold sineHorizontalEntry cappedHorizontalWarp cappedMeanCurvature
    intrinsicHorizontalGain meridianWarp cappedB
  ring_nf
  rw [meridianRadius_cos_square hS]
  field_simp [(paperA_pos (meridianRadius S s)).ne', hS]
  ring

theorem meridianCentralExpression_eq {S : ℝ} (hS : S ≠ 0) (m p s : ℝ) :
    meridianCentralExpression m p S s =
      sineCentralEntry m p S (meridianRadius S s) ((Real.cos (θ S s))^2) := by
  unfold meridianCentralExpression
  rw [meridianWarp_secondDeriv_ratio hS (hC S) (hC2 S),
    meridianWarp_logDerivative hS hA,
    meridianWarp_logDerivative hS (hC S), meridianWarp_logDerivative hS hF]
  unfold sineCentralEntry cappedCentralWarp meridianWarp
  ring

#print axioms meridianWarp_logDerivative
#print axioms meridianRadialExpression_eq
#print axioms meridianSphericalExpression_eq
#print axioms meridianHorizontalExpression_eq
#print axioms meridianCentralExpression_eq

end
end RicciVerification.Compact
