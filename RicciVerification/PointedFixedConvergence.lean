module

public import RicciVerification.PointedBallDistance
public import RicciVerification.PointedOpenCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform multiplicative convergence of the actual ambient distances
on every fixed genuine closed source ball. The actual compact tensor
limit, source properness, native chart injectivity and first-exit proof
supply all geometric inputs. No distance convergence is assumed. -/
@[expose] public section
open Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace RicciVerification.Pointed
noncomputable section

variable {p m : ℕ}

 theorem sphereMap_eventually_ambient_dist_bounds {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, ∀ x ∈ (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 T, ∀ y ∈ (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 T,
      @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toDist
          (sphereMap p m S hS x) (sphereMap p m S hS y) ≤ (1+ε)*(@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist) x y ∧
      (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist) x y ≤ (1+ε)*@dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toDist
        (sphereMap p m S hS x) (sphereMap p m S hS y) := by
  let c : ℝ := 1+min ε (1/10)
  have hcgt : 1 < c := by
    dsimp only [c]
    exact lt_add_of_pos_right _ (lt_min hε (by norm_num))
  have hcpos : 0 < c := zero_lt_one.trans hcgt
  let C : ℝ≥0 := ⟨c,hcpos.le⟩
  have hCpos : (0 : ℝ≥0) < C := hcpos
  have hCu : (C : ℝ) ≤ 11/10 := by
    have h := min_le_right ε (1/10 : ℝ)
    change c ≤ 11/10
    dsimp only [c]
    linarith
  have hCε : (C : ℝ) ≤ 1+ε := by
    have h := min_le_left ε (1/10 : ℝ)
    change c ≤ 1+ε
    dsimp only [c]
    linarith
  have hK : IsCompact ((@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 (4*T)) :=
    Cartesian.cartesian_closedBall_zero_isCompact (by positivity)
  obtain ⟨U,hU,hKU,hInj⟩ := sphereMap_eventually_injective_neighbourhood hK
  filter_upwards [pullbackTensor_eventually_norm_square_bounds hK hcgt,hInj] with S hbound hI
  intro hS x hx y hy
  have hb := ambient_dist_comparison_on_closedBall hS hT hCpos.ne' hCu
    ((hI hS).mono hKU) hbound x hx y hy
  constructor
  · exact hb.1.trans (mul_le_mul_of_nonneg_right hCε
      (@dist_nonneg _ (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace x y))
  · exact hb.2.trans (mul_le_mul_of_nonneg_right hCε
      (@dist_nonneg _ (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace
        (sphereMap p m S hS x) (sphereMap p m S hS y)))

#print axioms sphereMap_eventually_ambient_dist_bounds

end
end RicciVerification.Pointed
