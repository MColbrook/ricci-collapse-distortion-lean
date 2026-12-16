module

public import RicciVerification.CartesianRicci
public import RicciVerification.WarpedCurvature
public import RicciVerification.Completeness

/-! Actual global positive Ricci curvature for the exact source metric.
The genuine polar curvature lower bound is transported to Cartesian
coordinates and extended through the axis by continuity and density. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Bundle Manifold
open scoped ContDiff Manifold Bundle

namespace RicciVerification.Cartesian
noncomputable section

theorem ricciQuadratic_lower_nonaxis {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (q : Space p m) (hq : q.1 ≠ 0) (v : Space p m) :
    axisMargin q * metricTensor q v v ≤ ricciQuadratic q v := by
  obtain ⟨a, ha⟩ := warpedPolarAmbientMap_covers_nonaxis (⟨q, hq⟩ : nonaxis p m)
  change warpedPolarAmbientMap a = q at ha
  subst q
  obtain ⟨e, he⟩ := warpedPolarAmbientMap_isInvertible a
  have hsurj : Function.Surjective
      (mfderiv (warpedPolarModel p m) 𝓘(ℝ, Space p m) warpedPolarAmbientMap a) := by
    rw [← he]
    exact e.surjective
  obtain ⟨w, hw⟩ := hsurj ((tangentSpaceCastModel 𝓘(ℝ, Space p m)
    (warpedPolarAmbientMap a)).symm v)
  have hmetric := warpedPolarPullbackMetric_inner a w w
  rw [warpedPolarPullbackMetric, ContMDiffRiemannianMetric.pullback_inner,
    hw, riemannianMetric_inner] at hmetric
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hmetric
  have hric := ricciTensor_warpedPolar_to_Cartesian a w w
  rw [hw] at hric
  change ricciQuadratic (warpedPolarAmbientMap a) v =
    (warpedRiemannianMetric p m).ricciTensor a w w at hric
  have hmargin : axisMargin (warpedPolarAmbientMap a) = derivativeMargin (a.1.1 : ℝ) := by
    simp only [axisMargin, derivativeMargin, warpedPolarAmbientMap_baseU,
      warpedPolarAmbientMap_baseL]
  rw [hmargin, hmetric, hric]
  exact warpedRiemannianMetric_ricciTensor_lower hp hm a w

theorem ricciQuadratic_lower {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ q v : Space p m, axisMargin q * metricTensor q v v ≤ ricciQuadratic q v :=
  ricci_lower_extension (ricciQuadratic_lower_nonaxis hp hm)

theorem ricciQuadratic_positive {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ q v : Space p m, v ≠ 0 → 0 < ricciQuadratic q v :=
  ricci_positive_extension (ricciQuadratic_lower_nonaxis hp hm)

/-- Positive canonical Ricci trace on every nonzero genuine tangent vector,
including at the polar axis. -/
theorem riemannianMetric_ricciTensor_positive {p m : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (q : Space p m)
    (v : TangentSpace 𝓘(ℝ, Space p m) q) (hv : v ≠ 0) :
    0 < (riemannianMetric p m).ricciTensor q v v := by
  have hne : tangentSpaceCastModel 𝓘(ℝ, Space p m) q v ≠ 0 := by
    intro h
    apply hv
    exact (tangentSpaceCastModel 𝓘(ℝ, Space p m) q).injective (by simpa using h)
  simpa only [ricciQuadratic, ContinuousLinearEquiv.symm_apply_apply] using
    ricciQuadratic_positive hp hm q (tangentSpaceCastModel 𝓘(ℝ, Space p m) q v) hne

/-- Full Lemma 2.1: exact smooth metric, actual complete path distance,
and strictly positive actual Ricci curvature at all points. -/
theorem source_lemma_2_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    IsPaperMetric p m (riemannianMetric p m) (cartesianMetricSpace p m) ∧
      ∀ (q : Space p m) (v : TangentSpace 𝓘(ℝ, Space p m) q),
        v ≠ 0 → 0 < (riemannianMetric p m).ricciTensor q v v := by
  refine ⟨?_, riemannianMetric_ricciTensor_positive hp hm⟩
  exact ⟨riemannianMetric_inner p m, cartesianMetricSpace_edist_eq p m,
    cartesianMetricSpace_topology p m, cartesianMetricSpace_complete p m⟩

end
end RicciVerification.Cartesian
