module

public import RicciVerification.SuppliedMetricPath
public import RicciVerification.MetricRescaling

/-! True intrinsic distance comparison from tensor bounds along the actual
short competitors. The metric is always supplied explicitly; this allows
two metrics on one manifold without identifying their tangent norms. -/
@[expose] public section
open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Compare true intrinsic distances using the actual short C1 paths for
the source metric. The hypothesis only needs the tensor bound on these
paths, whose confinement can be proved separately. -/
theorem intrinsicEDist_le_mul_of_compare_on_short_paths
    (g0 g1 : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {C : ℝ} (hC : 0<C) {L : ℝ≥0∞} (x y : M)
    (hxy : MetricScaling.intrinsicEDist g0 x y<L)
    (hbound : ∀γ : ℝ → M,
      ContMDiffOn 𝓘(ℝ) I 1 γ (Icc (0 : ℝ) 1) → γ 0=x → γ 1=y →
      suppliedPathELength g0 γ 0 1<L →
        ∀t∈Icc (0 : ℝ) 1,∀v : TangentSpace I (γ t),
          g1.inner (γ t) v v≤C ^ 2*g0.inner (γ t) v v) :
    MetricScaling.intrinsicEDist g1 x y≤ENNReal.ofReal C*MetricScaling.intrinsicEDist g0 x y := by
  have hC0 : ENNReal.ofReal C≠0 := (ENNReal.ofReal_pos.mpr hC).ne'
  rw [←ENNReal.div_le_iff' hC0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g0.toRiemannianMetric⟩
  have hnear : Manifold.riemannianEDist I x y<min c L := lt_min hc hxy
  obtain ⟨γ,h0,h1,hγ,hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hnear
  have hlen0 : suppliedPathELength g0 γ 0 1<min c L := hlen
  have hcomp := suppliedPathELength_le_of_inner_le g0 g1 γ 0 1 C hC.le
    (hbound γ hγ h0 h1 (hlen0.trans_le (min_le_right _ _)))
  have hd : MetricScaling.intrinsicEDist g1 x y≤suppliedPathELength g1 γ 0 1 :=
    intrinsicEDist_le_suppliedPathELength g1 hγ h0 h1 zero_le_one
  apply (ENNReal.div_le_iff' hC0 ENNReal.ofReal_ne_top).mpr
  exact hd.trans (hcomp.trans (mul_le_mul_right (hlen0.le.trans (min_le_left _ _)) _))

#print axioms intrinsicEDist_le_mul_of_compare_on_short_paths
end
end RicciVerification.Geometry
