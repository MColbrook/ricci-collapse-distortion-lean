module

public import RicciVerification.BlowdownLimitDistance
public import RicciVerification.BlowdownTruncatedCoordinates
public import RicciVerification.RadialTransform
public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-! Genuine smooth limiting metric and contracting smooth maps on the
positive radial truncation. The metric is a real pullback of the proved
Euclidean/Grushin product; every derivative and contraction is derived
from the actual radius map, with no distance limit assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped BigOperators ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

local instance (δ : ℝ) (m : ℕ) : ConnectedSpace (TruncatedBase δ m) := truncatedRegion_connected δ m

 theorem truncatedToPositive_isInvertible {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a : TruncatedBase δ m) :
    (mfderiv 𝓘(ℝ,Reduced.Space m) (Cartesian.warpedBaseModel m) (truncatedToPositive hδ) a).IsInvertible :=
    (TauCeti.isInvertible_mfderiv_iff_injective (Cartesian.warpedBaseLinear m).toLinearEquiv.finrank_eq.symm).mpr
      (truncatedToPositive_injective_mfderiv hδ a)

 def truncatedLimitMetric (δ : ℝ) (m : ℕ) (hδ : 0<δ) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    (positiveLimitRiemannianMetric m).pullback (truncatedToPositive hδ)
      (by simpa using truncatedToPositive_contMDiff hδ m)
      (truncatedToPositive_injective_mfderiv hδ)

 @[instance_reducible] def truncatedLimitBundle (δ : ℝ) (m : ℕ) (hδ : 0<δ) :
    RiemannianBundle (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    ⟨(truncatedLimitMetric δ m hδ).toRiemannianMetric⟩

 @[instance_reducible] def limitBaseBundle (m : ℕ) :
    RiemannianBundle (fun a : Cartesian.WarpedBase m => TangentSpace (Cartesian.warpedBaseModel m) a) :=
    ⟨(positiveLimitRiemannianMetric m).toRiemannianMetric⟩

 @[instance_reducible] def truncatedLimitMetricSpace (δ : ℝ) (m : ℕ) (hδ : 0<δ) :
    MetricSpace (TruncatedBase δ m) := Geometry.pathMetric (truncatedLimitMetric δ m hδ)

 theorem truncatedLimitMetricSpace_topology (δ : ℝ) (m : ℕ) (hδ : 0<δ) :
    (truncatedLimitMetricSpace δ m hδ).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (TruncatedBase δ m)) := rfl

 theorem truncatedLimitMetricSpace_isRiemannian (δ : ℝ) (m : ℕ) (hδ : 0<δ) :
    letI := truncatedLimitBundle δ m hδ
    letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedLimitMetricSpace δ m hδ).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) :=
    Geometry.pathMetric_isRiemannian (truncatedLimitMetric δ m hδ)

 theorem limitBase_pathMetric_isRiemannian (m : ℕ) :
    letI := limitBaseBundle m
    letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveLimitPathMetric m).toPseudoEMetricSpace
    IsRiemannianManifold (Cartesian.warpedBaseModel m) (Cartesian.WarpedBase m) := by
  letI : ConnectedSpace Cartesian.positiveRadii := limitPositiveRadii_connected
  exact Geometry.pathMetric_isRiemannian (positiveLimitRiemannianMetric m)

 theorem truncatedLimitMetric_inner {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a : TruncatedBase δ m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) a) :
    (truncatedLimitMetric δ m hδ).inner a u v=
      limitTensor m a.val (NormedSpace.fromTangentSpace a.val (tangentSpaceOpenEquiv a u))
        (NormedSpace.fromTangentSpace a.val (tangentSpaceOpenEquiv a v)) := by
  rw [truncatedLimitMetric,ContMDiffRiemannianMetric.pullback_inner,positiveLimitRiemannianMetric_inner,
    truncatedToPositive_mfderiv,truncatedToPositive_mfderiv]
  rw [show Cartesian.warpedBaseToReduced (truncatedToPositive hδ a)=a.val from
    congrFun (truncatedToPositive_comp hδ m) a]
  simp only [NormedSpace.fromTangentSpace_apply]


 theorem truncatedToPositive_isLocalRiemannianIsometry {δ : ℝ} (hδ : 0<δ) (m : ℕ) :
    letI := truncatedLimitBundle δ m hδ
    letI := limitBaseBundle m
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ,Reduced.Space m) (Cartesian.warpedBaseModel m)
      (@truncatedToPositive δ hδ m) :=
    (positiveLimitRiemannianMetric m).isLocalRiemannianIsometry_pullback_of_isInvertible
      (by simpa using truncatedToPositive_contMDiff hδ m) (truncatedToPositive_isInvertible hδ)

 theorem limit_radialTransform_metric_le {m : ℕ} (T : ℝ → ℝ) (q v : Reduced.Space m)
    {d : ℝ} (hq : 0<Reduced.radial q) (hd : |d|≤1) (hge : Reduced.radial q≤T (Reduced.radial q)) :
    limitTensor m (radialTransform T q) (radialTransformDerivative m d v) (radialTransformDerivative m d v)≤
      limitTensor m q v v := by
  have hpos : 0<T (Reduced.radial q) := hq.trans_le hge
  have hi : (T (Reduced.radial q))⁻¹≤(Reduced.radial q)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hq hge
  have hi2 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi 2
  have hC := mul_le_mul_of_nonneg_right hi2 (sq_nonneg v.2.2.2)
  have hd2 : d^2≤1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg d) zero_le_one).mpr hd
  have hR : (d*Reduced.radial v)^2≤(Reduced.radial v)^2 := by
    simpa only [mul_pow,one_mul] using mul_le_mul_of_nonneg_right hd2 (sq_nonneg (Reduced.radial v))
  rw [limitTensor_apply,limitTensor_apply,radialTransformDerivative_apply]
  change (d*Reduced.radial v)*(d*Reduced.radial v)+
    ((∑ i,v.2.1 i*v.2.1 i)+∑ i,v.2.2.1 i*v.2.2.1 i)+
    (T (Reduced.radial q))⁻¹^2*(v.2.2.2*v.2.2.2)≤
      Reduced.radial v*Reduced.radial v+
        ((∑ i,v.2.1 i*v.2.1 i)+∑ i,v.2.2.1 i*v.2.2.1 i)+
        (Reduced.radial q)⁻¹^2*(v.2.2.2*v.2.2.2)
  nlinarith only [hR,hC]

 def limitSoftTruncated {m : ℕ} {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (q : Cartesian.WarpedBase m) : TruncatedBase δ m :=
    ⟨softRadialClamp ε δ (Cartesian.warpedBaseToReduced q),
      RadialSmoothing.clampRadius_gt_delta hε hδ _⟩

 theorem limitSoftTruncated_contMDiff {m : ℕ} {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ContMDiff (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) ∞ (@limitSoftTruncated m ε δ hε hδ) := by
  apply (ContMDiff.subtypeVal_comp_iff (truncatedRegion δ m) _).mp
  exact (softRadialClamp_contDiff hε hδ).contMDiff.comp (Cartesian.warpedBaseToReduced_contMDiff m)

 theorem limitSoftTruncated_mfderiv {m : ℕ} {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (q : Cartesian.WarpedBase m) (v : TangentSpace (Cartesian.warpedBaseModel m) q) :
    NormedSpace.fromTangentSpace (limitSoftTruncated hε hδ q).val
      (tangentSpaceOpenEquiv (limitSoftTruncated hε hδ q)
        (mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) (limitSoftTruncated hε hδ) q v))=
      radialTransformDerivative m (RadialSmoothing.clampDerivative ε δ (q.1 : ℝ))
        (Cartesian.warpedBaseLinear m v) := by
  have hF := (limitSoftTruncated_contMDiff hε hδ).mdifferentiableAt (x := q) (by simp)
  have hinc := (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞)).mdifferentiableAt
    (x := limitSoftTruncated hε hδ q) (by simp)
  have he : mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m)
      (Subtype.val : TruncatedBase δ m → Reduced.Space m) (limitSoftTruncated hε hδ q)
      (mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) (limitSoftTruncated hε hδ) q v)=
      tangentSpaceOpenEquiv (limitSoftTruncated hε hδ q)
        (mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) (limitSoftTruncated hε hδ) q v) := by
    rw [mfderiv_subtype_val]
    rfl
  rw [←he,←mfderiv_comp_apply q hinc hF]
  change mvfderiv (Cartesian.warpedBaseModel m)
    ((softRadialClamp ε δ) ∘ (@Cartesian.warpedBaseToReduced m)) q v=_
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    ((softRadialClamp_contDiff hε hδ).differentiable (by simp) _)
    ((Cartesian.warpedBaseToReduced_contMDiff m).mdifferentiableAt (by simp)) v,
    Cartesian.warpedBaseToReduced_mvfderiv]
  unfold softRadialClamp
  rw [(radialTransform_hasFDerivAt (Cartesian.warpedBaseToReduced q)
    (RadialSmoothing.clampRadius_hasDerivAt hε hδ _)).fderiv]
  rfl

 theorem limitSoftTruncated_native_bound {m : ℕ} {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (q : Cartesian.WarpedBase m) :
    letI := limitBaseBundle m
    letI := truncatedLimitBundle δ m hδ
    ∀v : TangentSpace (Cartesian.warpedBaseModel m) q,
      ‖mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) (limitSoftTruncated hε hδ) q v‖≤‖v‖ := by
  letI := limitBaseBundle m
  letI := truncatedLimitBundle δ m hδ
  intro v
  let L := mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) (limitSoftTruncated hε hδ) q
  have hs : limitTensor m (Cartesian.warpedBaseToReduced q)
      (Cartesian.warpedBaseLinear m v) (Cartesian.warpedBaseLinear m v)=‖v‖^2 := by
    rw [←positiveLimitRiemannianMetric_inner]
    exact real_inner_self_eq_norm_sq v
  have ht : limitTensor m (softRadialClamp ε δ (Cartesian.warpedBaseToReduced q))
      (radialTransformDerivative m (RadialSmoothing.clampDerivative ε δ (q.1 : ℝ)) (Cartesian.warpedBaseLinear m v))
      (radialTransformDerivative m (RadialSmoothing.clampDerivative ε δ (q.1 : ℝ)) (Cartesian.warpedBaseLinear m v))=‖L v‖^2 := by
    rw [←limitSoftTruncated_mfderiv hε hδ q v]
    change limitTensor m (limitSoftTruncated hε hδ q).val
      (NormedSpace.fromTangentSpace (limitSoftTruncated hε hδ q).val
        (tangentSpaceOpenEquiv (limitSoftTruncated hε hδ q) (L v)))
      (NormedSpace.fromTangentSpace (limitSoftTruncated hε hδ q).val
        (tangentSpaceOpenEquiv (limitSoftTruncated hε hδ q) (L v)))=‖L v‖^2
    rw [←truncatedLimitMetric_inner]
    exact real_inner_self_eq_norm_sq (L v)
  have hb := limit_radialTransform_metric_le (RadialSmoothing.clampRadius ε δ)
    (Cartesian.warpedBaseToReduced q) (Cartesian.warpedBaseLinear m v)
    (d := RadialSmoothing.clampDerivative ε δ (q.1 : ℝ)) q.1.property
    (RadialSmoothing.clampDerivative_abs_le_one hε hδ _)
    (by
      change (q.1 : ℝ)≤RadialSmoothing.clampRadius ε δ (q.1 : ℝ)
      simpa only [abs_of_pos q.1.property] using
        RadialSmoothing.clampRadius_ge_abs hε.le δ (q.1 : ℝ))
  change limitTensor m (softRadialClamp ε δ (Cartesian.warpedBaseToReduced q)) _ _≤_ at hb
  rw [ht,hs] at hb
  exact (sq_le_sq₀ (norm_nonneg (L v)) (norm_nonneg v)).mp hb

#print axioms truncatedLimitMetric_inner
#print axioms truncatedLimitMetricSpace_isRiemannian
#print axioms truncatedToPositive_isLocalRiemannianIsometry
#print axioms limit_radialTransform_metric_le
#print axioms limitSoftTruncated_mfderiv
#print axioms limitSoftTruncated_native_bound

end
end RicciVerification.Blowdown
