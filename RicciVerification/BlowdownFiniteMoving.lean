module

public import RicciVerification.BlowdownFixedPole
public import RicciVerification.BlowdownSourceNormalization
public import RicciVerification.PointedMetricRecenter

/-! Actual finite-radius-ratio moving-basepoint limit. Every source
basepoint is normalized by proved ambient isometries. Its image is the
literal target point at height r_i/R_i. Convergence of those heights and
the actual fixed-pole metric approximations give the full moving pointed
approximation property, without a subsequence or symmetry assumption. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace RicciVerification.Blowdown
noncomputable section

 theorem full_moving_finite_approximations {p m : ℕ} (hp : p≠0)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m) {u : ℝ}
    (hu : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i) atTop (𝓝 u)) :
    ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i : ℕ in atTop,∃f : Cartesian.Space p m → LimitSpace m,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m (hR i)) (limitMetric m)
          (q i) (pointAtHeight m u) f T ε := by
  let r (i : ℕ) : ℝ := Real.sqrt (Cartesian.radiusSquared (q i))
  let ρ (i : ℕ) : ℝ := r i/R i
  have hρ (i : ℕ) : 0≤ρ i := div_nonneg (Real.sqrt_nonneg _) (hR i).le
  have hu0 : 0≤u := ge_of_tendsto hu (Filter.Eventually.of_forall hρ)
  let M : ℝ := u+1
  have hM : 0<M := by dsimp [M];linarith only [hu0]
  let z (i : ℕ) : Cartesian.Space p m := canonicalRadialPoint p m (r i)
  intro T hT ε hε
  have hS : 0<T+M+1 := by linarith
  have hbase := hRtop.eventually
    (fullToLimit_eventually_pointed_approximation (p := p) (m := m) hp hS (by linarith : 0<ε/4))
  have hbound : ∀ᶠ i : ℕ in atTop,ρ i<M := hu.eventually
    (gt_mem_nhds (by dsimp [M];linarith : u<M))
  have hnear : ∀ᶠ i : ℕ in atTop,|ρ i-u|<ε/8 := by
    have h := hu.eventually (Metric.ball_mem_nhds u (by linarith : 0<ε/8))
    simpa only [Metric.mem_ball,Real.dist_eq] using h
  have hY : dist (limitBasepoint m) (pointAtHeight m u)≤M := by
    change dist (pointAtHeight m 0) (pointAtHeight m u)≤M
    rw [pointAtHeight_dist m (by norm_num) hu0,zero_sub,abs_neg,abs_of_nonneg hu0]
    dsimp [M]
    linarith
  filter_upwards [hbase,hbound,hnear] with i hbase hbound hnear
  have hX : @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m (hR i)).toDist 0 (z i)≤M :=
    (canonicalRadialPoint_scaled_origin_distance_le (hR i) (Real.sqrt_nonneg _)).trans hbound.le
  have hcenter : dist (fullToLimit (R i) (z i)) (pointAtHeight m u)<ε/8 := by
    rw [canonicalRadialPoint_target (hR i) (Real.sqrt_nonneg _),pointAtHeight_dist m (hρ i) hu0]
    exact hnear
  let g : Cartesian.Space p m → LimitSpace m :=
    Geometry.retargetPoint (fullToLimit (R i)) (z i) (pointAtHeight m u)
  have hg := Geometry.pointedApproximation_recenter
    (fullRescaledMetricSpace p m (hR i)) (limitMetric m) 0 (z i) (limitBasepoint m) (pointAtHeight m u)
    (fullToLimit (R i)) hT hε hX hY hcenter (hbase (hR i))
  refine ⟨g ∘ sourceNormalize (q i),?_⟩
  exact Geometry.pointedApproximation_precompose
    (fullRescaledMetricSpace p m (hR i)) (fullRescaledMetricSpace p m (hR i)) (limitMetric m)
    (q i) (z i) (pointAtHeight m u) (sourceNormalize (q i)) g
    (sourceNormalize_at_point (q i)) (sourceNormalize_divided_distance (hR i) (q i))
    (sourceNormalize_surjective (q i)) hg

#print axioms full_moving_finite_approximations
end
end RicciVerification.Blowdown
