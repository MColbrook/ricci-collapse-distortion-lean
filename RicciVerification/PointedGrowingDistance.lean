module

public import RicciVerification.PointedGrowingMetric
public import RicciVerification.PointedGrowingContainment
public import RicciVerification.PointedBallDistance
public import RicciVerification.PointedBasepoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual ambient distances on n^2-scale source balls under the exact
S=n^32 pointed charts. The genuine expanding tensor comparison and
proved source-ball containment supply the hypotheses of compact-ball
first exit. No growing ambient-distance comparison is assumed. -/
@[expose] public section
open Filter
open scoped Manifold ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem growing_eventually_ambient_dist_bounds {p m : ℕ} {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ x ∈ @Metric.closedBall (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 (A*(n : ℝ)^2),
      ∀ y ∈ @Metric.closedBall (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 (A*(n : ℝ)^2),
      @dist (Compact.Manifold p m)
          (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist
          (sphereMap p m (growingCap n) (growingCap_pos hn) x)
          (sphereMap p m (growingCap n) (growingCap_pos hn) y) ≤
        (1+ε)*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y ∧
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y ≤
        (1+ε)*@dist (Compact.Manifold p m)
          (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist
          (sphereMap p m (growingCap n) (growingCap_pos hn) x)
          (sphereMap p m (growingCap n) (growingCap_pos hn) y) := by
  let c : ℝ := 1+min ε (1/10)
  have hc : 1 < c := by
    dsimp only [c]
    exact lt_add_of_pos_right _ (lt_min hε (by norm_num))
  have hc0 : 0 < c := zero_lt_one.trans hc
  let Λ : ℝ≥0 := ⟨c,hc0.le⟩
  have hΛ : (0 : ℝ≥0) < Λ := hc0
  have hΛu : (Λ : ℝ) ≤ 11/10 := by
    have h := min_le_right ε (1/10 : ℝ)
    change c ≤ 11/10
    dsimp only [c]
    linarith only [h]
  have hΛε : (Λ : ℝ) ≤ 1+ε := by
    have h := min_le_left ε (1/10 : ℝ)
    change c ≤ 1+ε
    dsimp only [c]
    linarith only [h]
  filter_upwards [growing_pullbackTensor_eventually_norm_square_bounds (p := p) (m := m) hc,
    growingChart_eventually_contains_closedBall (p := p) (m := m)
      (C := 4*A) (mul_pos (by norm_num) hA)] with n hQ hB
  intro hn x hx y hy
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hT : 0 < A*(n : ℝ)^2 := mul_pos hA (sq_pos_of_pos hn0)
  have hContain :
      @Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
        0 (4*(A*(n : ℝ)^2)) ⊆ growingChart n := by
    rw [show 4*(A*(n : ℝ)^2)=(4*A)*(n : ℝ)^2 by ring]
    exact hB
  have hquad : ∀ q ∈
      @Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
        0 (4*(A*(n : ℝ)^2)), ∀ v : Cartesian.Space p m,
      pullbackTensor (growingCap n) q v v ≤ (Λ : ℝ)^2*Cartesian.metricTensor q v v ∧
        Cartesian.metricTensor q v v ≤ (Λ : ℝ)^2*pullbackTensor (growingCap n) q v v := by
    intro q hq v
    simpa only [show (Λ : ℝ)=c from rfl] using hQ q (hContain hq) v
  have hb := ambient_dist_comparison_on_closedBall (growingCap_pos hn) hT hΛ.ne' hΛu
    ((growing_sphereMap_injOn hn).mono hContain) hquad x hx y hy
  constructor
  · exact hb.1.trans (mul_le_mul_of_nonneg_right hΛε
      (@dist_nonneg _ (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace x y))
  · exact hb.2.trans (mul_le_mul_of_nonneg_right hΛε
      (@dist_nonneg _ (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toPseudoMetricSpace
        (sphereMap p m (growingCap n) (growingCap_pos hn) x)
        (sphereMap p m (growingCap n) (growingCap_pos hn) y)))

 theorem sphereMap_fst_of_axis {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Cartesian.Space p m) (hq : q.1=0) :
    (sphereMap p m S hS q).1=(sphereBasepoint p m).1 := by
  have hL : firstLinear p m q=0 := by
    ext i
    simp [firstLinear_apply,hq]
  change PoleRegularity.poleSphere p (S⁻¹,firstLinear p m q)=(sphereBasepoint p m).1
  rw [hL]
  simpa only [sphereMap,map_zero] using congrArg Prod.fst (sphereMap_zero p m S hS)

#print axioms growing_eventually_ambient_dist_bounds
#print axioms sphereMap_fst_of_axis

end
end RicciVerification.Pointed
