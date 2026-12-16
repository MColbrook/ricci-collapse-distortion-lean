module

public import RicciVerification.CompactDistance
public import RicciVerification.CompactMetricCoordinates
public import RicciVerification.MetricBonnetMyers

/-! Bonnet--Myers applied to the actual compact Riemannian path metric.
The actual quantitative Ricci inequality is an explicit proof input here;
no compact curvature conclusion is assumed by a definition or axiom.

Reuses the genuine complete-manifold Bonnet--Myers theorem in pinned
TauCeti, authors Axel Delaval, Zhiyuan Zhang and Leheng Chen, Apache-2.0.
License text: LICENSES/Apache-2.0.txt. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped Bundle ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem diameter_upper_of_ricci {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (hRic : ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      (1 / (2 * S ^ 2)) * (riemannianMetric p m S hS).inner q u u ≤
        (riemannianMetric p m S hS).ricciTensor q u u) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    Metric.diam (Set.univ : Set (Manifold p m)) ≤
      Real.pi * Real.sqrt (2 * ((p + 2 * m + 2 : ℝ) - 1)) * S := by
  let g := riemannianMetric p m S hS
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : @CompleteSpace (Manifold p m) (pathMetricSpace p m S hS).toUniformSpace :=
    pathMetricSpace_complete p m S hS
  have hdim : 1 < Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1))) := by
    rw [model_finrank]
    omega
  have h := Geometry.metric_diameter_upper_of_ricci (I := model p m) g
    (pathMetricSpace_isRiemannian p m S hS)
    (by positivity : 0 < (1 / (2 * S ^ 2) : ℝ)) hdim hRic
  rw [model_finrank] at h
  have harg : ((↑(p + 2 * m + 2) : ℝ) - 1) / (1 / (2 * S ^ 2)) =
      (2 * ((p + 2 * m + 2 : ℝ) - 1)) * S ^ 2 := by
    push_cast
    field_simp <;> ring
  have hnonneg : 0 ≤ 2 * ((p + 2 * m + 2 : ℝ) - 1) := by
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [harg, Real.sqrt_mul hnonneg, Real.sqrt_sq_eq_abs, abs_of_pos hS] at h
  simpa only [mul_assoc] using h

#print axioms diameter_upper_of_ricci

end
end RicciVerification.Compact