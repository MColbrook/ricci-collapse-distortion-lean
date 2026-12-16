module

public import RicciVerification.BlowdownLimitMetric
public import RicciVerification.MetricPathPresentation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import Mathlib.Analysis.Normed.Module.Connected

/-! Genuine path distance of the positive limiting tensor and its exact
isometry to the L2 Euclidean/Grushin product. The smooth tensor and its
actual intrinsic distance are established separately, with no completeness
assumption on the positive Grushin interior. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped BigOperators ContDiff Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem limitPositiveRadii_connected : ConnectedSpace Cartesian.positiveRadii := by
  change ConnectedSpace (Set.Ioi (0 : ℝ))
  exact isConnected_iff_connectedSpace.mp ⟨⟨1,by norm_num⟩,isPreconnected_Ioi⟩

 @[instance_reducible] def positiveLimitPathMetric (m : ℕ) : MetricSpace (Cartesian.WarpedBase m) :=
    letI : ConnectedSpace Cartesian.positiveRadii := limitPositiveRadii_connected
    Geometry.pathMetric (positiveLimitRiemannianMetric m)

 theorem positiveLimitPathMetric_topology (m : ℕ) :
    (positiveLimitPathMetric m).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (Cartesian.WarpedBase m)) := rfl

 theorem positiveLimitPathMetric_edist_eq (m : ℕ) (x y : Cartesian.WarpedBase m) :
    @edist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toEDist x y=
      MetricScaling.intrinsicEDist (positiveLimitRiemannianMetric m) x y := rfl

 theorem positiveLimit_intrinsicEDist_eq_product (m : ℕ) (x y : Cartesian.WarpedBase m) :
    MetricScaling.intrinsicEDist (positiveLimitRiemannianMetric m) x y=
      MetricScaling.intrinsicEDist (productLimitRiemannianMetric m)
        (positiveCoordinates m x) (positiveCoordinates m y) := by
  letI : RiemannianBundle (fun q : Cartesian.WarpedBase m => TangentSpace (Cartesian.warpedBaseModel m) q) :=
    ⟨(positiveLimitRiemannianMetric m).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : Horizontal m × Grushin.PositiveSpace =>
      TangentSpace ((𝓘(ℝ,Horizontal m)).prod Grushin.model) q) :=
    ⟨(productLimitRiemannianMetric m).toRiemannianMetric⟩
  change Manifold.riemannianEDist (Cartesian.warpedBaseModel m) x y=
    Manifold.riemannianEDist ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
      (positiveCoordinates m x) (positiveCoordinates m y)
  have hΦx : positiveCoordinatesDiffeomorph m x=positiveCoordinates m x := rfl
  have hΦy : positiveCoordinatesDiffeomorph m y=positiveCoordinates m y := rfl
  simpa only [ContMDiffRiemannianMetric.coe_pullbackRiemannianIsometry,hΦx,hΦy] using
    ((productLimitRiemannianMetric m).pullbackRiemannianIsometry
    (positiveCoordinatesDiffeomorph m) (positiveCoordinates_smooth m)
      (fun q => (positiveCoordinates_invertible m q).injective)).riemannianEDist_eq x y |>.symm

section PositiveFactor
local instance : MetricSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace
local instance : PseudoMetricSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace.toPseudoMetricSpace
local instance : PseudoEMetricSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace.toPseudoEMetricSpace
local instance : UniformSpace Grushin.PositiveSpace := Grushin.positiveMetricSpace.toUniformSpace
local instance : Dist Grushin.PositiveSpace := Grushin.positiveMetricSpace.toDist
local instance : EDist Grushin.PositiveSpace := Grushin.positiveMetricSpace.toEDist

 theorem positiveLimitPathMetric_dist_eq (m : ℕ) (x y : Cartesian.WarpedBase m) :
    @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist x y=
      Real.sqrt (dist (positiveCoordinates m x).1 (positiveCoordinates m y).1^2+
        @dist Grushin.PositiveSpace Grushin.positiveMetricSpace.toDist
          (positiveCoordinates m x).2 (positiveCoordinates m y).2^2) := by
  have hp := Geometry.intrinsicEDist_euclidean_prod_eq_l2 Grushin.riemannianMetric
    Grushin.positiveMetricSpace_isRiemannian
    (positiveCoordinates m x).1 (positiveCoordinates m y).1
    (positiveCoordinates m x).2 (positiveCoordinates m y).2
  have he := (positiveLimitPathMetric_edist_eq m x y).trans
    ((positiveLimit_intrinsicEDist_eq_product m x y).trans hp)
  rw [@edist_dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toPseudoMetricSpace] at he
  have h := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (@dist_nonneg (Cartesian.WarpedBase m)
    (positiveLimitPathMetric m).toPseudoMetricSpace x y),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using h

 def positiveLimitToProduct (m : ℕ) (q : Cartesian.WarpedBase m) : PositiveLimitSpace m :=
    WithLp.toLp 2 (positiveCoordinates m q)

 theorem positiveLimitPathMetric_dist_eq_product (m : ℕ) (x y : Cartesian.WarpedBase m) :
    @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist x y=
      @dist (PositiveLimitSpace m) (positiveLimitMetric m).toDist
        (positiveLimitToProduct m x) (positiveLimitToProduct m y) := by
  change @dist (Cartesian.WarpedBase m) (positiveLimitPathMetric m).toDist x y=
    dist (positiveLimitToProduct m x) (positiveLimitToProduct m y)
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat,Real.sqrt_eq_rpow,
    WithLp.fst,WithLp.snd,positiveLimitToProduct,WithLp.ofLp_toLp]
  simpa only [Real.sqrt_eq_rpow] using positiveLimitPathMetric_dist_eq m x y

 theorem positiveLimitToProduct_isometry (m : ℕ) :
    @Isometry (Cartesian.WarpedBase m) (PositiveLimitSpace m)
      (positiveLimitPathMetric m).toPseudoEMetricSpace (positiveLimitMetric m).toPseudoEMetricSpace
      (positiveLimitToProduct m) := by
  letI : MetricSpace (Cartesian.WarpedBase m) := positiveLimitPathMetric m
  letI : MetricSpace (PositiveLimitSpace m) := positiveLimitMetric m
  letI : PseudoMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoMetricSpace
  letI : PseudoMetricSpace (PositiveLimitSpace m) := (positiveLimitMetric m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (PositiveLimitSpace m) := (positiveLimitMetric m).toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro x y
  exact (positiveLimitPathMetric_dist_eq_product m x y).symm
end PositiveFactor

#print axioms positiveLimitPathMetric_edist_eq
#print axioms positiveLimit_intrinsicEDist_eq_product
#print axioms positiveLimitPathMetric_dist_eq
#print axioms positiveLimitToProduct_isometry
end
end RicciVerification.Blowdown
