module

public import RicciVerification.ComparisonEmbeddingInversePaths
public import RicciVerification.ComparisonEuclideanTarget
public import RicciVerification.ComparisonProductUpper

/-! The global genuine comparison Euclidean embedding: the inverse
estimate is first derived on actual meridian coordinates, then extended
through both poles by continuity and density. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold InnerProductGeometry
open scoped Bundle ContDiff Manifold Topology NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

theorem euclideanEmbedding_meridian_dist_sq {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (a b : MeridianDomain p m)
    (ha : a.1.1 ∈ Set.Icc 0 (Real.pi*S)) (hb : b.1.1 ∈ Set.Icc 0 (Real.pi*S)) :
    dist (euclideanEmbedding S (meridianSphereMap S a)) (euclideanEmbedding S (meridianSphereMap S b))^2 =
      (a.1.1-b.1.1)^2+
      ‖paperF (meridianRadius S a.1.1) • (a.2 : Cartesian.AngularAmbient p)-
        paperF (meridianRadius S b.1.1) • (b.2 : Cartesian.AngularAmbient p)‖^2+
      ‖(a.1.2 : HopfAmbient m)-(b.1.2 : HopfAmbient m)‖^2 := by
  have hpa : meridianProjection S (meridianSphereMap S a) = a.1.1 :=
    (show meridianProjection S (meridianSphereMap S a) =
      meridianProjection S (meridianCurve S a.1.2 a.1.1) from rfl).trans
        (meridianProjection_curve hS a.1.2 ha)
  have hpb : meridianProjection S (meridianSphereMap S b) = b.1.1 :=
    (show meridianProjection S (meridianSphereMap S b) =
      meridianProjection S (meridianCurve S b.1.2 b.1.1) from rfl).trans
        (meridianProjection_curve hS b.1.2 hb)
  rw [euclideanEmbedding_dist_sq,hpa,hpb,sq_abs]
  change (a.1.1-b.1.1)^2+
    ‖WithLp.toLp 2 (poleLatitudeMap S (latitudeSphere S (a.1.1,a.2)),(a.1.2 : HopfAmbient m))-
      WithLp.toLp 2 (poleLatitudeMap S (latitudeSphere S (b.1.1,b.2)),(b.1.2 : HopfAmbient m))‖^2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd]
  rw [poleLatitudeMap_latitudeSphere,poleLatitudeMap_latitudeSphere]
  ring

theorem euclideanEmbedding_inverse_sq_away {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S)
    (x y : Manifold p m) (hx : AwayFromPoles x) (hy : AwayFromPoles y) :
    (compactDistance hS x y)^2 ≤ (1+Real.pi^2/4)*dist (euclideanEmbedding S x) (euclideanEmbedding S y)^2 := by
  obtain ⟨a,ha,rfl⟩ := meridianSphereMap_covers_awayFromPoles hS x hx
  obtain ⟨b,hb,rfl⟩ := meridianSphereMap_covers_awayFromPoles hS y hy
  have hprod := compactDistance_prod_sq_le hS (meridianSphereMap S a) (meridianSphereMap S b)
  have hfirst := poleDistance_latitude_sq_le hp hS ha hb a.2 b.2
  have hround := roundDistance_le_chord a.1.2 b.1.2
  have hround0 : 0 ≤ roundDistance a.1.2 b.1.2 :=
    @dist_nonneg _ (roundPathMetricSpace m).toPseudoMetricSpace _ _
  have hroundsq := (sq_le_sq₀ hround0
    (mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (norm_nonneg _))).mpr hround
  rw [mul_pow,div_pow,show (2 : ℝ)^2=4 by norm_num] at hroundsq
  change (compactDistance hS (meridianSphereMap S a) (meridianSphereMap S b))^2 ≤
    (poleDistance hS (latitudeSphere S (a.1.1,a.2)) (latitudeSphere S (b.1.1,b.2)))^2+
      (roundDistance a.1.2 b.1.2)^2 at hprod
  rw [euclideanEmbedding_meridian_dist_sq hS a b ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩]
  nlinarith only [hprod,hfirst,hroundsq,sq_nonneg ‖(a.1.2 : HopfAmbient m)-(b.1.2 : HopfAmbient m)‖]

theorem euclideanEmbedding_inverse_sq {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S)
    (x y : Manifold p m) :
    (compactDistance hS x y)^2 ≤ (1+Real.pi^2/4)*dist (euclideanEmbedding S x) (euclideanEmbedding S y)^2 := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  have hf : Continuous (@euclideanEmbedding p m S) := (euclideanEmbedding_lipschitz hS).continuous
  have hclosed : IsClosed {z : Manifold p m × Manifold p m |
      (compactDistance hS z.1 z.2)^2 ≤ (1+Real.pi^2/4)*dist (euclideanEmbedding S z.1) (euclideanEmbedding S z.2)^2} :=
    isClosed_le ((continuous_fst.dist continuous_snd).pow 2)
      (continuous_const.mul (((hf.comp continuous_fst).dist (hf.comp continuous_snd)).pow 2))
  have hsubset : ({z : Manifold p m | AwayFromPoles z} ×ˢ {z : Manifold p m | AwayFromPoles z}) ⊆
      {z : Manifold p m × Manifold p m |
        (compactDistance hS z.1 z.2)^2 ≤ (1+Real.pi^2/4)*dist (euclideanEmbedding S z.1) (euclideanEmbedding S z.2)^2} := by
    intro z hz
    exact euclideanEmbedding_inverse_sq_away hp hS z.1 z.2 hz.1 hz.2
  exact (closure_minimal hsubset hclosed) ((awayFromPoles_dense p m).prod (awayFromPoles_dense p m) (x,y))

theorem euclideanEmbedding_inverse {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S)
    (x y : Manifold p m) :
    compactDistance hS x y ≤ Real.sqrt (1+Real.pi^2/4)*dist (euclideanEmbedding S x) (euclideanEmbedding S y) := by
  apply (sq_le_sq₀ (@dist_nonneg _ (pathMetricSpace p m S hS).toPseudoMetricSpace x y)
    (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact euclideanEmbedding_inverse_sq hp hS x y

end
end RicciVerification.Comparison
