module

public import RicciVerification.MovingBlowdownTensorLimit
public import RicciVerification.FlatBlowdownMetric
public import RicciVerification.BlowdownCompactRegions

/-! Native metric consequences of the actual escaping moving-tensor limit.
The limit is the proved literal Euclidean pullback, positive on every
Cartesian tangent vector. Thresholds precede all compact-region points
and tangent vectors; no ambient distance comparison is an input. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingTensor_eventually_relative_bounds {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {K : Set (Reduced.Space m)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in l,∀q∈K,∀v : Reduced.Space m,
      (1-ε)*flatTensor m v v≤movingTensor m (r i) (scale i) q v v ∧
      movingTensor m (r i) (scale i) q v v≤(1+ε)*flatTensor m v v :=
    Geometry.compact_tensor_bounds_of_tendstoUniformlyOn hK (fun _ => flatTensor m)
      continuousOn_const (fun _ _ v hv => flatTensor_positive v hv)
      (fun i q => movingTensor m (r i) (scale i) q)
      (movingTensor_tendstoUniformlyOn hr hrel hscale hK) hε

 theorem movingMetrics_eventually_factor_on_compact {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {K : Set (Reduced.Space m)} (hK : IsCompact K)
    {C : ℝ} (hC : 1<C) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q∈K,∀v : TangentSpace 𝓘(ℝ,Reduced.Space m) q,
      (movingMetric m (r i) (scale i) hR).inner q v v≤C ^ 2*(flatRiemannianMetric m).inner q v v ∧
      (flatRiemannianMetric m).inner q v v≤C ^ 2*(movingMetric m (r i) (scale i) hR).inner q v v := by
  have hC0 : 0<C := by linarith
  have hC2 : 0<C ^ 2 := sq_pos_of_pos hC0
  have hC21 : 1<C ^ 2 := by nlinarith
  have hε : 0<1-(C ^ 2)⁻¹ := by
    have hi : (C ^ 2)⁻¹<1 := by
      rw [←one_div]
      apply (div_lt_iff₀ hC2).mpr
      simpa only [one_mul] using hC21
    linarith
  filter_upwards [movingTensor_eventually_relative_bounds hr hrel hscale hK hε] with i hi hR q hq v
  have hb := hi q hq (NormedSpace.fromTangentSpace q v)
  rw [←flatRiemannianMetric_inner,←movingMetric_inner hR] at hb
  exact relative_inner_bounds_to_factor
    (by by_cases hv : v=0
        · subst v; simp
        · exact ((flatRiemannianMetric m).pos q v hv).le) hC hb.1 hb.2

#print axioms movingTensor_eventually_relative_bounds
#print axioms movingMetrics_eventually_factor_on_compact
end
end RicciVerification.Blowdown