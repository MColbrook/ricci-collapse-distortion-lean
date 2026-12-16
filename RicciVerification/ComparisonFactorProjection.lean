module

public import RicciVerification.ComparisonFactorDistance
public import RicciVerification.ComparisonFiberGeometry
public import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-! Actual first-factor distances are bounded by the actual comparison
product distance. This uses the genuine differential of the projection,
not an identity with the ordinary maximum product metric. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped Bundle ContDiff Manifold NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

def poleDistance {p : ℕ} {S : ℝ} (hS : 0 < S) (x y : PoleSphere p) : ℝ :=
  @dist (PoleSphere p) (polePathMetricSpace p S hS).toDist x y

theorem poleDistance_le {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) :
    poleDistance hS x.1 y.1 ≤ compactDistance hS x y := by
  letI : RiemannianBundle (fun q : PoleSphere p => TangentSpace (𝓡 (p+1)) q) :=
    ⟨(poleMetric p S hS).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : Compact.HopfSphere m => TangentSpace (𝓡 (2*m+1)) q) :=
    ⟨(roundMetric m).toRiemannianMetric⟩
  letI := metricRiemannianBundle p m S hS
  have hn : ∀ q : Manifold p m, ∀ v : TangentSpace (model p m) q,
      ‖mfderiv (model p m) (𝓡 (p+1)) (Prod.fst : Manifold p m → PoleSphere p) q v‖ ≤ (1 : ℝ≥0)*‖v‖ := by
    intro q v
    simp only [NNReal.coe_one,one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [(poleMetric p S hS).norm_sq,(riemannianMetric p m S hS).norm_sq,
      TauCeti.mfderiv_fst_apply,riemannianMetric,ContMDiffRiemannianMetric.prodTangentSpace_inner,tangentSpaceProdEquiv_apply]
    have hp : 0 ≤ (roundMetric m).inner q.2 v.2 v.2 := by
      by_cases hv : v.2 = 0
      · simp [hv]
      · exact ((roundMetric m).pos q.2 v.2 hv).le
    change (poleMetric p S hS).inner q.1 v.1 v.1 ≤
      (poleMetric p S hS).inner q.1 v.1 v.1+(roundMetric m).inner q.2 v.2 v.2
    linarith only [hp]
  have hd := TauCeti.Manifold.riemannianEDist_le_mul (I := model p m) (J := 𝓡 (p+1))
    (f := (Prod.fst : Manifold p m → PoleSphere p)) contMDiff_fst one_ne_zero hn x y
  simp only [ENNReal.coe_one,one_mul] at hd
  have he : @edist (PoleSphere p) (polePathMetricSpace p S hS).toEDist x.1 y.1 ≤
      @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist x y := by
    rw [pathMetricSpace_edist_eq]
    exact hd
  have htop : @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist x y ≠ ⊤ := by
    exact @edist_ne_top (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace x y
  have hf := ENNReal.toReal_mono htop he
  rw [← @dist_edist (PoleSphere p) (polePathMetricSpace p S hS).toPseudoMetricSpace x.1 y.1,
    ← @dist_edist (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace x y] at hf
  exact hf

end
end RicciVerification.Comparison
