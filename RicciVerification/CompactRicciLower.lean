module

public import RicciVerification.CompactWarpedRicci
public import RicciVerification.CompactFiberDistances
public import RicciVerification.CompactRicciExtension
public import RicciVerification.CompactDiameterUpper
import Mathlib.Tactic.Linarith

/-! Actual global quantitative Ricci lower bound of the compact source
construction. The four coefficient bounds apply to its genuine warped
Ricci tensor, and actual smooth Ricci continuity extends the estimate
through both poles. The final bound has no assumed curvature conclusion.
-/

@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

/-- The actual positive-meridian Ricci tensor dominates g/(2S^2). -/
theorem warpedMetric_ricci_lower {S : ℝ} {p m : ℕ} (hS : 16 ≤ S)
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (a : OpenPolar S p m)
    (u : TangentSpace (openPolarModel p m) a) :
    (1/(2*S^2))*(warpedMetric S p m (by linarith)).inner a u u ≤
      (warpedMetric S p m (by linarith)).ricciTensor a u u := by
  have hs : 0 < S := by linarith
  have hr : 0 < meridianRadius S a.1.1 := mul_pos hs (meridian_sin_pos hs a.1.1.property)
  have hm1 : (1 : ℝ) ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hm2 : (m : ℝ) ≤ 2 := by rcases hm with rfl | rfl <;> norm_num
  have hpR : (9 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨hR, hSph, hH, hC⟩ := meridianExpressions_lower hS hr hm1 hm2 hpR
  have hHr : 0 ≤ globalHorizontalWeight S a.1.1 * hopfHorizontalForm a.1.2 u.1.2 u.1.2 :=
    mul_nonneg (globalHorizontalWeight_pos hs _).le (hopfHorizontalForm_nonneg _ _)
  have hCr : 0 ≤ globalVerticalWeight S a.1.1 *
      (hopfOneForm a.1.2 u.1.2 * hopfOneForm a.1.2 u.1.2) :=
    mul_nonneg (globalVerticalWeight_pos hs _).le (mul_self_nonneg _)
  have hFr : 0 ≤ (globalSphereWarp S a.1.1)^2 * Cartesian.roundBilinearForm a.2 u.2 u.2 :=
    mul_nonneg (sq_nonneg _) (Cartesian.roundBilinearForm_nonneg _ _)
  have hRt := mul_le_mul_of_nonneg_right hR (mul_self_nonneg u.1.1)
  have hHt := mul_le_mul_of_nonneg_right hH hHr
  have hCt := mul_le_mul_of_nonneg_right hC hCr
  have hFt := mul_le_mul_of_nonneg_right hSph hFr
  have hmetric : (warpedMetric S p m hs).inner a u u =
      u.1.1*u.1.1 + globalHorizontalWeight S a.1.1 * hopfHorizontalForm a.1.2 u.1.2 u.1.2 +
      globalVerticalWeight S a.1.1 * (hopfOneForm a.1.2 u.1.2*hopfOneForm a.1.2 u.1.2) +
      (globalSphereWarp S a.1.1)^2 * Cartesian.roundBilinearForm a.2 u.2 u.2 := by
    rw [warpedMetric_inner, baseMetric_inner]
    rfl
  rw [warpedMetric_ricciTensor_eq hs, hmetric]
  unfold compactWarpedRicciForm
  nlinarith only [hRt, hHt, hCt, hFt]

/-- Global compact source Ricci bound, including both collapsing poles. -/
theorem riemannianMetric_ricci_lower {S : ℝ} {p m : ℕ} (hS : 16 ≤ S)
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      (1/(2*S^2))*(riemannianMetric p m S (by linarith)).inner q u u ≤
        (riemannianMetric p m S (by linarith)).ricciTensor q u u := by
  have hs : 0 < S := by linarith
  apply ricci_lower_extension (riemannianMetric p m S hs) (1/(2*S^2))
  intro q hq u
  obtain ⟨a, rfl⟩ := polarMap_covers_awayFromPoles hs q hq
  obtain ⟨v, hv⟩ := (polarMap_isInvertible hs a).surjective u
  rw [← hv, polarMap_metric_pairing hs, ricciTensor_warped_to_compact hs]
  exact warpedMetric_ricci_lower hS hp hm a v

/-- The source's exact upper diameter bound, now without a Ricci hypothesis. -/
theorem diameter_upper {p m : ℕ} {S : ℝ} (hS : 16 ≤ S)
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S (by linarith)
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S (by linarith)).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S (by linarith)).toPseudoEMetricSpace
    Metric.diam (Set.univ : Set (Manifold p m)) ≤
      Real.pi * Real.sqrt (2*((p+2*m+2 : ℝ)-1))*S := by
  exact diameter_upper_of_ricci (by linarith : 0 < S) (riemannianMetric_ricci_lower hS hp hm)

#print axioms warpedMetric_ricci_lower
#print axioms riemannianMetric_ricci_lower
#print axioms diameter_upper

end
end RicciVerification.Compact
