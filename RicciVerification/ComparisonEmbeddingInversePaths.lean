module

public import RicciVerification.ComparisonEmbeddingPaths
public import RicciVerification.ComparisonEmbeddingAlgebra
public import RicciVerification.ComparisonFactorProjection

/-! Actual inverse path estimate for the comparison latitude factor.
Every path estimate is for the genuine ambient comparison distance;
first-factor projection then gives its actual intrinsic factor distance. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold InnerProductGeometry
open scoped Bundle ContDiff Manifold NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

theorem latitude_pair_path_bound {p m : ℕ} (hp : p ≠ 0) {S s t : ℝ} (hS : 0 < S)
    (hs : s ∈ Set.Ioo 0 (Real.pi*S)) (ht : t ∈ Set.Ioo 0 (Real.pi*S))
    (z : HopfSphere m) (x y : Cartesian.RoundSphere p) :
    compactDistance hS (meridianSphereMap S ((s,z),x)) (meridianSphereMap S ((t,z),y)) ≤
      |s-t|+min (paperF (meridianRadius S s)) (paperF (meridianRadius S t))*
        angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  have hRs := (rayCurve_lipschitz hS z x).dist_le_mul s t
  have hRt := (rayCurve_lipschitz hS z y).dist_le_mul s t
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hRs hRt
  change compactDistance hS (meridianSphereMap S ((s,z),x)) (meridianSphereMap S ((t,z),x)) ≤ |s-t| at hRs
  change compactDistance hS (meridianSphereMap S ((s,z),y)) (meridianSphereMap S ((t,z),y)) ≤ |s-t| at hRt
  have hAs := embedding_angular_distance_le_angle hp hS hs z x y
  have hAt := embedding_angular_distance_le_angle hp hS ht z x y
  change compactDistance hS (meridianSphereMap S ((s,z),x)) (meridianSphereMap S ((s,z),y)) ≤ _ at hAs
  change compactDistance hS (meridianSphereMap S ((t,z),x)) (meridianSphereMap S ((t,z),y)) ≤ _ at hAt
  rcases le_total (paperF (meridianRadius S s)) (paperF (meridianRadius S t)) with h | h
  · rw [min_eq_left h]
    have hT := dist_triangle (meridianSphereMap S ((s,z),x))
      (meridianSphereMap S ((s,z),y)) (meridianSphereMap S ((t,z),y))
    change compactDistance hS _ _ ≤ compactDistance hS _ _+compactDistance hS _ _ at hT
    linarith only [hT,hAs,hRt]
  · rw [min_eq_right h]
    have hT := dist_triangle (meridianSphereMap S ((s,z),x))
      (meridianSphereMap S ((t,z),x)) (meridianSphereMap S ((t,z),y))
    change compactDistance hS _ _ ≤ compactDistance hS _ _+compactDistance hS _ _ at hT
    linarith only [hT,hAt,hRs]

theorem poleDistance_latitude_sq_le {p : ℕ} (hp : p ≠ 0) {S s t : ℝ} (hS : 0 < S)
    (hs : s ∈ Set.Ioo 0 (Real.pi*S)) (ht : t ∈ Set.Ioo 0 (Real.pi*S))
    (x y : Cartesian.RoundSphere p) :
    (poleDistance hS (latitudeSphere S (s,x)) (latitudeSphere S (t,y)))^2 ≤
      (1+Real.pi^2/4)*((s-t)^2+
        ‖paperF (meridianRadius S s) • (x : Cartesian.AngularAmbient p)-
          paperF (meridianRadius S t) • (y : Cartesian.AngularAmbient p)‖^2) := by
  have hA : 0 ≤ paperF (meridianRadius S s) := (paperF_pos (mul_pos hS (meridian_sin_pos hS hs))).le
  have hB : 0 ≤ paperF (meridianRadius S t) := (paperF_pos (mul_pos hS (meridian_sin_pos hS ht))).le
  have hmin : 0 ≤ min (paperF (meridianRadius S s)) (paperF (meridianRadius S t)) := le_min hA hB
  have hangle := unit_angle_le_pi_half_chord (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p)
    (by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
    (by simpa only [Metric.mem_sphere,dist_zero_right] using y.property)
  have hw := min_weight_mul_chord_le hA hB (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p)
    (by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
    (by simpa only [Metric.mem_sphere,dist_zero_right] using y.property)
  have ha := mul_le_mul_of_nonneg_left hangle hmin
  have hb := mul_le_mul_of_nonneg_left hw (show 0 ≤ Real.pi/2 by positivity)
  have hpath := latitude_pair_path_bound hp hS hs ht (unitHopf 0) x y
  have hproj := poleDistance_le hS (meridianSphereMap S ((s,unitHopf 0),x))
    (meridianSphereMap S ((t,unitHopf 0),y))
  have hd : poleDistance hS (latitudeSphere S (s,x)) (latitudeSphere S (t,y)) ≤
      |s-t|+(Real.pi/2)*‖paperF (meridianRadius S s) • (x : Cartesian.AngularAmbient p)-
          paperF (meridianRadius S t) • (y : Cartesian.AngularAmbient p)‖ := by
    change poleDistance hS (latitudeSphere S (s,x)) (latitudeSphere S (t,y)) ≤ _ at hproj
    nlinarith only [hpath,hproj,ha,hb]
  have hsq := (sq_le_sq₀ (show 0 ≤ poleDistance hS _ _ from @dist_nonneg _ (polePathMetricSpace p S hS).toPseudoMetricSpace _ _)
    (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))).mpr hd
  have hc := radial_angular_cauchy |s-t|
    ‖paperF (meridianRadius S s) • (x : Cartesian.AngularAmbient p)-
      paperF (meridianRadius S t) • (y : Cartesian.AngularAmbient p)‖ (Real.pi/2)
  simpa only [sq_abs,div_pow,show (2 : ℝ)^2=4 by norm_num] using hsq.trans hc

end
end RicciVerification.Comparison
