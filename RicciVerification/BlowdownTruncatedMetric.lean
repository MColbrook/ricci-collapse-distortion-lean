module

public import RicciVerification.BlowdownRescaledMetric
public import RicciVerification.TruncatedBaseDistance

/-! Genuine intrinsic truncation of the actual rescaled blowdown metric.
Positive rescaling is a smooth diffeomorphism of the two open truncation
regions. Pullback and constant metric scaling transport the already proved
intrinsic distance equality; a local-isometry shortcut is not assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

local instance (δ : ℝ) (m : ℕ) : ConnectedSpace (TruncatedBase δ m) := truncatedRegion_connected δ m

 def truncatedRescalingMap {δ R : ℝ} (hR : 0<R) {m : ℕ} (a : TruncatedBase δ m) :
    TruncatedBase (R*δ) m :=
    ⟨rescaling m R a.val,by change R*δ<R*Reduced.radial a.val; exact mul_lt_mul_of_pos_left a.property hR⟩

 def truncatedInverseRescalingMap {δ R : ℝ} (hR : 0<R) {m : ℕ} (a : TruncatedBase (R*δ) m) :
    TruncatedBase δ m :=
    ⟨inverseRescaling m R a.val,by
      change δ<R⁻¹*Reduced.radial a.val
      rw [mul_comm,←div_eq_mul_inv]
      apply (lt_div_iff₀ hR).mpr
      have ha : R*δ<Reduced.radial a.val := a.property
      nlinarith⟩

 theorem truncatedRescalingMap_contMDiff {δ R : ℝ} (hR : 0<R) (m : ℕ) :
    ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) ∞ (@truncatedRescalingMap δ R hR m) := by
  apply (ContMDiff.subtypeVal_comp_iff (truncatedRegion (R*δ) m) _).mp
  exact (rescaling m R).contDiff.contMDiff.comp
    (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞))

 theorem truncatedInverseRescalingMap_contMDiff {δ R : ℝ} (hR : 0<R) (m : ℕ) :
    ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) ∞ (@truncatedInverseRescalingMap δ R hR m) := by
  apply (ContMDiff.subtypeVal_comp_iff (truncatedRegion δ m) _).mp
  exact (inverseRescaling m R).contDiff.contMDiff.comp
    (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞))

 def truncatedRescalingDiffeomorph (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    (TruncatedBase δ m)≃ₘ^∞⟮𝓘(ℝ,Reduced.Space m),𝓘(ℝ,Reduced.Space m)⟯(TruncatedBase (R*δ) m) where
  toEquiv := ⟨truncatedRescalingMap hR,truncatedInverseRescalingMap hR,
    (by intro a;apply Subtype.ext;exact inverseRescaling_left hR.ne' a.val),
    (by intro a;apply Subtype.ext;exact inverseRescaling_right hR.ne' a.val)⟩
  contMDiff_toFun := truncatedRescalingMap_contMDiff hR m
  contMDiff_invFun := truncatedInverseRescalingMap_contMDiff hR m

 @[simp] theorem truncatedRescalingDiffeomorph_val {δ R : ℝ} {m : ℕ} (hR : 0<R)
    (a : TruncatedBase δ m) : (truncatedRescalingDiffeomorph δ m hR a).val=rescaling m R a.val := rfl

 theorem truncatedRescaling_isInvertible {δ R : ℝ} {m : ℕ} (hR : 0<R) (a : TruncatedBase δ m) :
    (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (truncatedRescalingDiffeomorph δ m hR) a).IsInvertible :=
    (truncatedRescalingDiffeomorph δ m hR).isInvertible_mfderiv (x := a) (by simp)

 def truncatedCoordinateMetric (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    (truncatedMetric (R*δ) m).pullback (truncatedRescalingDiffeomorph δ m hR)
      (by simpa using (truncatedRescalingDiffeomorph δ m hR).contMDiff)
      (fun a => (truncatedRescaling_isInvertible hR a).injective)

 def truncatedRescaledMetric (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    MetricScaling.rescale (truncatedCoordinateMetric δ m hR) (R⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hR))

 @[instance_reducible] def truncatedRescaledBundle (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    RiemannianBundle (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    ⟨(truncatedRescaledMetric δ m hR).toRiemannianMetric⟩

 @[instance_reducible] def truncatedRescaledMetricSpace (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    MetricSpace (TruncatedBase δ m) := Geometry.pathMetric (truncatedRescaledMetric δ m hR)

 theorem truncatedRescaledMetricSpace_topology (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    (truncatedRescaledMetricSpace δ m hR).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (TruncatedBase δ m)) := rfl

 theorem truncatedRescaledMetricSpace_isRiemannian (δ : ℝ) (m : ℕ) {R : ℝ} (hR : 0<R) :
    letI := truncatedRescaledBundle δ m hR
    letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedRescaledMetricSpace δ m hR).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) :=
    Geometry.pathMetric_isRiemannian (truncatedRescaledMetric δ m hR)

 theorem truncatedRescaledMetric_inner {δ R : ℝ} {m : ℕ} (hR : 0<R) (a : TruncatedBase δ m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) a) :
    (truncatedRescaledMetric δ m hR).inner a u v=
      rescaledTensor m R a.val (tangentSpaceOpenEquiv a u) (tangentSpaceOpenEquiv a v) := by
  have hD := (truncatedRescalingDiffeomorph δ m hR).contMDiff.mdifferentiableAt (x := a) (by simp)
  have hinc := (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞)).mdifferentiableAt
    (x := truncatedRescalingDiffeomorph δ m hR a) (by simp)
  have hcoords (w : TangentSpace 𝓘(ℝ,Reduced.Space m) a) :
      NormedSpace.fromTangentSpace (rescaling m R a.val)
        (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m)
          (Subtype.val : TruncatedBase (R*δ) m → Reduced.Space m)
          (truncatedRescalingDiffeomorph δ m hR a)
          (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m)
            (truncatedRescalingDiffeomorph δ m hR) a w))=
        rescaling m R (tangentSpaceOpenEquiv a w) := by
    rw [←mfderiv_comp_apply a hinc hD]
    change NormedSpace.fromTangentSpace (rescaling m R a.val)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m)
        ((rescaling m R) ∘ (Subtype.val : TruncatedBase δ m → Reduced.Space m)) a w)=_
    rw [mfderiv_comp_apply a (rescaling m R).hasFDerivAt.differentiableAt.mdifferentiableAt
      ((contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞)).mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv,(rescaling m R).hasFDerivAt.fderiv,mfderiv_subtype_val]
    rfl
  rw [truncatedRescaledMetric,MetricScaling.rescale_inner,truncatedCoordinateMetric,
    ContMDiffRiemannianMetric.pullback_inner,truncatedMetric,ContMDiffRiemannianMetric.pullback_inner,
    Cartesian.riemannianMetric_inner]
  change R⁻¹^2*Cartesian.metricTensor (rescaling m R a.val)
    (NormedSpace.fromTangentSpace (rescaling m R a.val) _)
    (NormedSpace.fromTangentSpace (rescaling m R a.val) _)=_
  rw [hcoords,hcoords]
  rfl

 theorem truncatedCoordinateMetric_intrinsicEDist {δ R : ℝ} {m : ℕ} (hR : 0<R)
    (a b : TruncatedBase δ m) :
    MetricScaling.intrinsicEDist (truncatedCoordinateMetric δ m hR) a b=
      MetricScaling.intrinsicEDist (truncatedMetric (R*δ) m)
        (truncatedRescalingDiffeomorph δ m hR a) (truncatedRescalingDiffeomorph δ m hR b) := by
  have h := @TauCeti.RiemannianIsometry.riemannianEDist_eq
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (TruncatedBase δ m) _ _ ⟨(truncatedCoordinateMetric δ m hR).toRiemannianMetric⟩
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (TruncatedBase (R*δ) m) _ _ (truncatedBundle (R*δ) m)
    ((truncatedMetric (R*δ) m).pullbackRiemannianIsometry
      (truncatedRescalingDiffeomorph δ m hR)
      (by simpa using (truncatedRescalingDiffeomorph δ m hR).contMDiff)
      (fun q => (truncatedRescaling_isInvertible hR q).injective)) a b
  simpa only [MetricScaling.intrinsicEDist,truncatedCoordinateMetric,
    ContMDiffRiemannianMetric.coe_pullbackRiemannianIsometry] using h.symm

 theorem truncatedRescaledMetricSpace_dist_eq {δ R : ℝ} {m : ℕ} (hδ : 0<δ) (hR : 0<R)
    (a b : TruncatedBase δ m) :
    @dist (TruncatedBase δ m) (truncatedRescaledMetricSpace δ m hR).toDist a b=
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a.val b.val := by
  have ht : MetricScaling.intrinsicEDist (truncatedMetric (R*δ) m)
      (truncatedRescalingDiffeomorph δ m hR a) (truncatedRescalingDiffeomorph δ m hR b)=
      ENNReal.ofReal (@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (rescaling m R a.val) (rescaling m R b.val)) := by
    change @edist (TruncatedBase (R*δ) m) (truncatedMetricSpace (R*δ) m).toEDist _ _=_
    rw [@edist_dist (TruncatedBase (R*δ) m) (truncatedMetricSpace (R*δ) m).toPseudoMetricSpace,
      truncated_dist_eq (mul_pos hR hδ)]
    rfl
  have he : @edist (TruncatedBase δ m) (truncatedRescaledMetricSpace δ m hR).toEDist a b=
      ENNReal.ofReal R⁻¹*ENNReal.ofReal (@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (rescaling m R a.val) (rescaling m R b.val)) := by
    change MetricScaling.intrinsicEDist (truncatedRescaledMetric δ m hR) a b=_
    rw [truncatedRescaledMetric,MetricScaling.intrinsicEDist_rescale_sq _ (inv_pos.mpr hR),
      truncatedCoordinateMetric_intrinsicEDist,ht]
  rw [@edist_dist (TruncatedBase δ m) (truncatedRescaledMetricSpace δ m hR).toPseudoMetricSpace,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)] at he
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (@dist_nonneg (TruncatedBase δ m)
    (truncatedRescaledMetricSpace δ m hR).toPseudoMetricSpace a b),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hR.le)
      (@dist_nonneg (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace _ _))] at hreal
  rw [rescaledMetricSpace_dist hR]
  simpa only [div_eq_mul_inv,mul_comm] using hreal

#print axioms truncatedRescalingDiffeomorph
#print axioms truncatedRescaledMetric_inner
#print axioms truncatedRescaledMetricSpace_isRiemannian
#print axioms truncatedCoordinateMetric_intrinsicEDist
#print axioms truncatedRescaledMetricSpace_dist_eq

end
end RicciVerification.Blowdown
