module

public import RicciVerification.MetricLocalDistance
public import TauCeti.Geometry.Manifold.Riemannian.Distance.LocalCoverage

/-! Ambient two-sided distance comparison from genuine local differential
bounds and compact-ball injectivity. The inverse estimate is the pinned
TauCeti LocalCoverage first-exit theorem; its hypotheses are retained
explicitly and are supplied by the actual pointed-chart construction.
The distances here are the full ambient Riemannian distances. -/
@[expose] public section
open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold NNReal

namespace RicciVerification.Geometry
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)] [IsRiemannianManifold J N]

 theorem edist_le_mul_of_norm_le_mfderiv_on_compact_eball {f : M → N}
    {p y : M} {R r : ℝ≥0∞} {C : ℝ≥0}
    (hf : IsLocalDiffeomorphOn I J 1 f (Metric.closedEBall p R))
    (hinj : InjOn f (Metric.closedEBall p R)) (hC : C ≠ 0)
    (hcompact : IsCompact (Metric.closedEBall p R)) (hr : (C : ℝ≥0∞)*r ≤ R)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖v‖ ≤ C*‖mfderiv I J f x v‖)
    (hy : y ∈ Metric.eball p R) (htarget : f y ∈ Metric.eball (f p) r) :
    edist p y ≤ (C : ℝ≥0∞)*edist (f p) (f y) := by
  obtain ⟨z,hz,hzy,hzdist⟩ :=
    hf.exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv
      hinj hC hcompact hr hbound htarget
  have heq : z = y := hinj (Metric.eball_subset_closedEBall hz)
    (Metric.eball_subset_closedEBall hy) hzy
  simpa only [heq] using hzdist

/-- The factor tends to one when the two actual native differential bounds
do. Compact-ball first exit excludes shorter target paths leaving the
coordinate image; no ambient distance lower bound is assumed. -/
 theorem ambient_edist_two_sided_on_compact_eball {f : M → N}
    {p y : M} {R : ℝ≥0∞} {C : ℝ≥0}
    (hf : IsLocalDiffeomorphOn I J 1 f (Metric.closedEBall p R))
    (hinj : InjOn f (Metric.closedEBall p R)) (hC : C ≠ 0)
    (hcompact : IsCompact (Metric.closedEBall p R))
    (hupper : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖mfderiv I J f x v‖ ≤ C*‖v‖)
    (hlower : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖v‖ ≤ C*‖mfderiv I J f x v‖)
    (hy : y ∈ Metric.eball p R)
    (hgap : (C : ℝ≥0∞)*((C : ℝ≥0∞)*edist p y) < R) :
    edist (f p) (f y) ≤ (C : ℝ≥0∞)*edist p y ∧
      edist p y ≤ (C : ℝ≥0∞)*edist (f p) (f y) := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC
  have hu := edist_le_mul_of_norm_mfderiv_le_on_eball
    (hf.contMDiffOn.mono Metric.eball_subset_closedEBall) hC hupper hy
  have ht : f y ∈ Metric.eball (f p) (R/(C : ℝ≥0∞)) := by
    rw [Metric.mem_eball']
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).2
    rw [mul_comm]
    exact (mul_le_mul_right hu (C : ℝ≥0∞)).trans_lt hgap
  exact ⟨hu,edist_le_mul_of_norm_le_mfderiv_on_compact_eball hf hinj hC hcompact
    (by rw [ENNReal.mul_div_cancel hC0 ENNReal.coe_ne_top]) hlower hy ht⟩

#print axioms edist_le_mul_of_norm_le_mfderiv_on_compact_eball
#print axioms ambient_edist_two_sided_on_compact_eball

end
end RicciVerification.Geometry
