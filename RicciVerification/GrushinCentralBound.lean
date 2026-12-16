module

public import RicciVerification.GrushinDistance

/-! A genuine lower bound on central motion in the Grushin metric.
The canonical ball-wise Riemannian mean-value inequality is reused from
Tau Ceti MetricBridge (Apache-2.0; itself attributed there to Giada Franz).
No alternate distance or comparison hypothesis is supplied. -/
@[expose] public section
open Bundle Manifold Filter TauCeti.Manifold
open scoped Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin
noncomputable section

/-- The actual central coordinate. -/
def central (q : PositiveSpace) : ℝ := q.2

theorem central_contMDiff : ContMDiff model 𝓘(ℝ,ℝ) ∞ central := contMDiff_snd

theorem central_mvfderiv (q : PositiveSpace) (v : TangentSpace model q) :
    mvfderiv model central q v = v.2 := by
  change mfderiv model 𝓘(ℝ,ℝ) Prod.snd q v = v.2
  rw [mfderiv_snd]
  rfl

section ActualMetric
local instance centralRiemannianBundle : RiemannianBundle (fun q : PositiveSpace => TangentSpace model q) :=
  ⟨riemannianMetric.toRiemannianMetric⟩
local instance centralMetricSpace : MetricSpace PositiveSpace := positiveMetricSpace
local instance centralPseudoMetricSpace : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance centralPseudoEMetricSpace : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance centralRiemannianManifold : IsRiemannianManifold model PositiveSpace := positiveMetricSpace_isRiemannian

/-- The exact source metric bounds central speed by radius times speed. -/
theorem central_derivative_norm_le (q : PositiveSpace) (v : TangentSpace model q) :
    ‖mvfderiv model central q v‖ ≤ (q.1 : ℝ)*‖v‖ := by
  rw [central_mvfderiv]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg q.1.property.le (norm_nonneg _))).mp
  rw [Real.norm_eq_abs,sq_abs,mul_pow,riemannianMetric.norm_sq,riemannianMetric_inner]
  have hc : (q.1 : ℝ)^2*((q.1 : ℝ)⁻¹)^2 = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ q.1.property.ne',one_pow]
  calc
    (v.2 : ℝ)^2 = (q.1 : ℝ)^2*(((q.1 : ℝ)⁻¹)^2*(v.2*v.2)) := by
      rw [← mul_assoc,hc,one_mul]
      ring
    _ ≤ (q.1 : ℝ)^2*(v.1*v.1+((q.1 : ℝ)⁻¹)^2*(v.2*v.2)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_self_nonneg v.1)) (sq_nonneg _)

/-- A ball cannot exceed its centre's radius plus its actual metric radius. -/
theorem radial_le_of_mem_ball {p y : PositiveSpace} {R : ℝ} (hy : y ∈ Metric.ball p R) :
    (y.1 : ℝ) ≤ (p.1 : ℝ)+R := by
  have hr := radial_dist_le y p
  have hs := le_abs_self ((y.1 : ℝ)-(p.1 : ℝ))
  have hd : dist y p < R := hy
  linarith

/-- Actual central displacement satisfies the source Grushin quadratic bound. -/
theorem central_distance_bound (p q : PositiveSpace) :
    |q.2-p.2| ≤ ((p.1 : ℝ)+@dist PositiveSpace positiveMetricSpace.toDist p q)*
      @dist PositiveSpace positiveMetricSpace.toDist p q := by
  have hlim : Tendsto (fun R : ℝ => ((p.1 : ℝ)+R)*dist p q)
      (𝓝[>] (dist p q)) (𝓝 (((p.1 : ℝ)+dist p q)*dist p q)) :=
    (by fun_prop : Continuous (fun R : ℝ => ((p.1 : ℝ)+R)*dist p q)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with R hR
  simp only [Set.mem_Ioi] at hR
  have hK0 : 0 ≤ (p.1 : ℝ)+R :=
    add_nonneg (show 0 < (p.1 : ℝ) from p.1.property).le (dist_nonneg.trans hR.le)
  have h := TauCeti.Manifold.norm_sub_le_mul_dist_of_mem_ball
    (I := model) (f := central) (p := p) (x := q) (r := R)
    ((central_contMDiff.of_le (by simp)).contMDiffOn) hK0 (fun y hy v => by
      exact (central_derivative_norm_le y v).trans
        (mul_le_mul_of_nonneg_right (radial_le_of_mem_ball hy) (norm_nonneg _)))
    (by simpa only [Metric.mem_ball,dist_comm] using hR)
  simpa only [central,Real.norm_eq_abs] using h

end ActualMetric
end
end RicciVerification.Grushin
