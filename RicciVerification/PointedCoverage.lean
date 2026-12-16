module

public import RicciVerification.PointedFixedConvergence
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual target-ball coverage by the native pointed charts, derived
from canonical compact-ball first exit. This supplies approximate
surjectivity in the pointed metric limit, rather than assuming it. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped ContDiff ENNReal Manifold NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem sphereMap_preimage_edist_bound {p m : ℕ} {S : ℝ} (hS : 0 < S)
    {C : ℝ≥0} (hC : C ≠ 0) {R r : ℝ≥0∞}
    (hcompact : IsCompact
      (@Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 R))
    (hinj : Set.InjOn (sphereMap p m S hS)
      (@Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 R))
    (hbound : ∀ q ∈
      @Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 R,
      ∀ v : Cartesian.Space p m,
        pullbackTensor S q v v ≤ (C : ℝ)^2*Cartesian.metricTensor q v v ∧
        Cartesian.metricTensor q v v ≤ (C : ℝ)^2*pullbackTensor S q v v)
    (hr : (C : ℝ≥0∞)*r ≤ R) {y : Compact.Manifold p m}
    (hy : @edist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toEDist
      (sphereMap p m S hS 0) y < r) :
    ∃ x : Cartesian.Space p m,
      @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 x < R ∧
      sphereMap p m S hS x = y ∧
      @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 x ≤
        (C : ℝ≥0∞)*@edist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toEDist
          (sphereMap p m S hS 0) y := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Compact.metricRiemannianBundle p m S hS
  have hCpos : 0 < (C : ℝ) := by
    exact_mod_cast (show (0 : ℝ≥0) < C from pos_iff_ne_zero.mpr hC)
  have hC2 : 0 < (C : ℝ)^2 := pow_pos hCpos _
  have hlo (q : Cartesian.Space p m) (hq : q ∈ @Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 R)
      (v : Cartesian.Space p m) :
      ((C : ℝ)^2)⁻¹*Cartesian.metricTensor q v v ≤ pullbackTensor S q v v := by
    exact (inv_mul_le_iff₀ hC2).2 ((hbound q hq v).2)
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) 1
      (sphereMap p m S hS) (@Metric.closedEBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 R) := fun q =>
    (sphereMap_isLocalDiffeomorphAt_of_lower (p := p) (m := m) (c := ((C : ℝ)^2)⁻¹)
      hS (inv_pos.mpr hC2) q.val (hlo q.val q.property)).of_le
      (by simp)
  have hn (q : Cartesian.Space p m) (hq : q ∈ @Metric.eball (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist 0 R)
      (u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q) :=
    (sphereMap_native_norm_bounds hS C.coe_nonneg q
      (hbound q (@Metric.eball_subset_closedEBall R (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toEDist 0 q hq)) u).2
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : MetricSpace (Compact.Manifold p m) := Compact.pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Compact.Manifold p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (Compact.pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toUniformSpace
  letI : UniformSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  letI : Dist (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toDist
  letI : EDist (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    Cartesian.cartesianMetricSpace_isRiemannian p m
  letI : IsRiemannianManifold (Compact.model p m) (Compact.Manifold p m) :=
    Compact.pathMetricSpace_isRiemannian p m S hS
  obtain ⟨x,hx,hxy,hxd⟩ :=
    hloc.exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv hinj hC hcompact hr hn
      (Metric.mem_eball'.2 hy)
  exact ⟨x,Metric.mem_eball'.1 hx,hxy,hxd⟩

variable {p m : ℕ}

/-- Every point of a fixed actual target ball has a chart preimage at
source distance at most (1+epsilon) times that radius, eventually. -/
 theorem sphereMap_eventually_ball_coverage {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, ∀ y : Compact.Manifold p m,
      @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toDist
        (sphereMap p m S hS 0) y ≤ T →
      ∃ x : Cartesian.Space p m, (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist) 0 x ≤ (1+ε)*T ∧ sphereMap p m S hS x = y := by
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
  intro hS y hy
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : MetricSpace (Compact.Manifold p m) := Compact.pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Cartesian.Space p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : WeakPseudoEMetricSpace (Compact.Manifold p m) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (Compact.pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : UniformSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toUniformSpace
  letI : UniformSpace (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toUniformSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  letI : Dist (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toDist
  letI : EDist (Compact.Manifold p m) := (Compact.pathMetricSpace p m S hS).toEDist
  have hclosed : Metric.closedEBall (0 : Cartesian.Space p m) (ENNReal.ofReal (4*T)) = (@Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace) 0 (4*T) :=
    Metric.closedEBall_ofReal (by positivity)
  have hcompact : IsCompact (Metric.closedEBall (0 : Cartesian.Space p m) (ENNReal.ofReal (4*T))) := by
    rw [hclosed]
    exact hK
  have hr : (C : ℝ≥0∞)*ENNReal.ofReal (2*T) ≤ ENNReal.ofReal (4*T) := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_right hCu (by positivity : 0 ≤ 2*T)
    nlinarith only [h,hT]
  have hnear : edist (sphereMap p m S hS 0) y < ENNReal.ofReal (2*T) := by
    rw [edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2*T)).2
    linarith
  obtain ⟨x,hxR,hxy,hxd⟩ := sphereMap_preimage_edist_bound hS hCpos.ne' hcompact
    (by simpa only [hclosed] using (hI hS).mono hKU)
    (by simpa only [hclosed,show (C : ℝ) = c from rfl] using hbound) hr hnear
  have hreal := ENNReal.toReal_mono (by finiteness) hxd
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,
    @edist_dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace,
    @edist_dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg _ (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 x),
    ENNReal.toReal_ofReal (@dist_nonneg _ (Compact.pathMetricSpace p m S hS).toPseudoMetricSpace
      (sphereMap p m S hS 0) y)] at hreal
  refine ⟨x,hreal.trans ?_,hxy⟩
  exact (mul_le_mul_of_nonneg_left hy C.coe_nonneg).trans
    (mul_le_mul_of_nonneg_right hCε hT.le)

#print axioms sphereMap_preimage_edist_bound
#print axioms sphereMap_eventually_ball_coverage

end
end RicciVerification.Pointed
