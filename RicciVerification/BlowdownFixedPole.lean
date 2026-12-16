module

public import RicciVerification.PointedMetricApproximation
public import RicciVerification.BlowdownFullDistance
public import RicciVerification.BlowdownFullCoverage

/-! Actual fixed-pole metric approximation limit of the complete paper
manifold. The source ordinary metric is exactly d_g/R; the target is the
literal completed L2 Euclidean/Grushin product. The disclosed notion uses
pointed epsilon approximations with the standard target-radius loss.
Every required estimate is proved for all sufficiently large scales,
without passage to a subsequence. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem fullToLimit_eventually_pointed_approximation {p m : ℕ} (hp : p≠0) {T ε : ℝ}
    (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR) (limitMetric m)
        0 (limitBasepoint m) (fullToLimit R) T ε := by
  have hd := fullToLimit_eventually_distance_error (m := m) hp hT hε
  have hc : ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀y : LimitSpace m,
      dist (limitBasepoint m) y<T-ε →
        ∃x : Cartesian.Space p m,
          @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 x<T ∧
          dist (fullToLimit R x) y<ε := by
    by_cases hsmall : 0<T-ε
    · filter_upwards [fullToLimit_eventually_covers_ball p m hsmall hε] with R hc hR y hy
      obtain ⟨x,hx,hxy⟩ := hc hR y hy
      exact ⟨x,by simpa only [sub_add_cancel] using hx,hxy⟩
    · exact Filter.Eventually.of_forall (fun R hR y hy => by
        have hn : 0≤dist (limitBasepoint m) y := dist_nonneg
        exfalso
        linarith only [hn,hy,le_of_not_gt hsmall])
  filter_upwards [hd,hc] with R hd hc hR
  exact ⟨fullToLimit_zero p m R,hd hR,hc hR⟩

 /-- The actual fixed-pole blowdown of the paper metric, in the explicit
pointed metric approximation sense; p,m are unrestricted except p>0. -/
 theorem full_fixed_pole_metric_limit {p m : ℕ} (hp : p≠0) :
    Geometry.HasPositiveScalePointedMetricLimit
      (fun (R : ℝ) (hR : 0<R) => fullRescaledMetricSpace p m hR)
      (limitMetric m) (0 : Cartesian.Space p m) (limitBasepoint m) := by
  intro T hT ε hε
  filter_upwards [fullToLimit_eventually_pointed_approximation (m := m) hp hT hε] with R hR hpos
  exact ⟨fullToLimit R,hR hpos⟩

#print axioms fullToLimit_eventually_pointed_approximation
#print axioms full_fixed_pole_metric_limit
end
end RicciVerification.Blowdown
