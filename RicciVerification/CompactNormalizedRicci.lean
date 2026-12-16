module

public import RicciVerification.CompactRicciLower
public import RicciVerification.CompactNormalizedGeometry
public import RicciVerification.MetricRescaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Diameter normalization of the actual smooth compact source metric.
Its (0,2)-Ricci tensor is unchanged by the proven constant scaling, and the
actual source lower diameter yields the claimed pi^2/2 tensor bound. -/

@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

def normalizedRiemannianMetric (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (model p m) ∞
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
  MetricScaling.rescale (riemannianMetric p m S hS)
    (((compactDiameter (p := p) (m := m) (S := S) hS)⁻¹)^2)
    (sq_pos_of_pos (inv_pos.mpr (compactDiameter_pos (p := p) (m := m) (S := S) hS)))

theorem normalizedRiemannianMetric_inner {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (u v : TangentSpace (model p m) q) :
    (normalizedRiemannianMetric p m S hS).inner q u v =
      (((compactDiameter (p := p) (m := m) (S := S) hS)⁻¹)^2)*
        (riemannianMetric p m S hS).inner q u v := by
  exact MetricScaling.rescale_inner _ _ _ _ _

/-- The actual smooth diameter-normalized source metric has Ricci at
least (pi^2/2)g, including both poles. -/
theorem normalizedRiemannianMetric_ricci_lower {S : ℝ} {p m : ℕ} (hS : 16 ≤ S)
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      (Real.pi^2/2)*(normalizedRiemannianMetric p m S (by linarith)).inner q u u ≤
        (normalizedRiemannianMetric p m S (by linarith)).ricciTensor q u u := by
  have hs : 0 < S := by linarith
  let D : ℝ := compactDiameter (p := p) (m := m) (S := S) hs
  have hd : 0 < D := compactDiameter_pos (p := p) (m := m) (S := S) hs
  have hdlo : Real.pi*S ≤ D := compactDiameter_lower (p := p) (m := m) (S := S) hs
  have hc : 0 < (D⁻¹)^2 := sq_pos_of_pos (inv_pos.mpr hd)
  have hcoef : Real.pi^2/2 ≤ (1/(2*S^2))/((D⁻¹)^2) := by
    have he : (1/(2*S^2))/((D⁻¹)^2) = D^2/(2*S^2) := by field_simp [hd.ne', hs.ne']
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < 2*S^2)).mpr
    have hsq := pow_le_pow_left₀ (mul_pos Real.pi_pos hs).le hdlo 2
    nlinarith
  have hb := MetricScaling.rescale_ricci_lower (riemannianMetric p m S hs) hc
    (riemannianMetric_ricci_lower hS hp hm)
  intro q u
  have hnonneg : 0 ≤ (normalizedRiemannianMetric p m S hs).inner q u u := by
    letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
      ⟨(normalizedRiemannianMetric p m S hs).toRiemannianMetric⟩
    change 0 ≤ inner ℝ u u
    exact real_inner_self_nonneg
  exact (mul_le_mul_of_nonneg_right hcoef hnonneg).trans (hb q u)

/-- The actual intrinsic extended distance is divided by the actual
diameter, independently of any chosen external metric-space presentation. -/
theorem normalizedRiemannianMetric_intrinsicEDist {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (x y : Manifold p m) :
    MetricScaling.intrinsicEDist (normalizedRiemannianMetric p m S hS) x y =
      ENNReal.ofReal ((compactDiameter (p := p) (m := m) (S := S) hS)⁻¹) *
        MetricScaling.intrinsicEDist (riemannianMetric p m S hS) x y := by
  exact MetricScaling.intrinsicEDist_rescale_sq (riemannianMetric p m S hS)
    (inv_pos.mpr (compactDiameter_pos (p := p) (m := m) (S := S) hS)) x y

#print axioms normalizedRiemannianMetric_inner
#print axioms normalizedRiemannianMetric_ricci_lower
#print axioms normalizedRiemannianMetric_intrinsicEDist

end
end RicciVerification.Compact
