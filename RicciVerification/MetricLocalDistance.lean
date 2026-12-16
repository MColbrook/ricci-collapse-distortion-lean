module

public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! A local version of the genuine Riemannian derivative-distance bound.
The canonical ball-image theorem of the pinned TauCeti Distance module
controls actual ambient distances, using near-minimizing smooth paths.
Taking every smaller radius gives the sharp radial inequality below.
No intrinsic distance on a coordinate subset is introduced. -/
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

 theorem edist_le_mul_of_norm_mfderiv_le_on_eball {f : M → N} {p y : M}
    {R : ℝ≥0∞} {C : ℝ≥0}
    (hf : ContMDiffOn I J 1 f (Metric.eball p R)) (hC : C ≠ 0)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖mfderiv I J f x v‖ ≤ C*‖v‖) (hy : y ∈ Metric.eball p R) :
    edist (f p) (f y) ≤ (C : ℝ≥0∞)*edist p y := by
  rw [← ENNReal.div_le_iff' (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hsub : Metric.eball p (min c R) ⊆ Metric.eball p R :=
    Metric.eball_subset_eball (min_le_right _ _)
  have hnear : y ∈ Metric.eball p (min c R) := by
    rw [Metric.mem_eball']
    exact lt_min hc (Metric.mem_eball'.1 hy)
  have hmaps := (hf.mono hsub).image_eball_subset_of_norm_mfderiv_le hC
    (fun x hx v => hbound x (hsub hx) v)
  have hdist : edist (f p) (f y) < (C : ℝ≥0∞)*min c R :=
    Metric.mem_eball'.1 (hmaps ⟨y,hnear,rfl⟩)
  exact (ENNReal.div_le_iff' (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top).2
    (hdist.le.trans (mul_le_mul_right (min_le_left _ _) _))

#print axioms edist_le_mul_of_norm_mfderiv_le_on_eball

end
end RicciVerification.Geometry
