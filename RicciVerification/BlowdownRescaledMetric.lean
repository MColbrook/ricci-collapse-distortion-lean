module

public import RicciVerification.BlowdownRescalingEquiv
public import RicciVerification.Completeness
public import RicciVerification.BlowdownTensorLimit
public import RicciVerification.MetricPathPresentation
public import RicciVerification.MetricRescaling
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-! The genuine smooth blowdown metric in the paper's rescaled coordinates.
It is the actual pullback of g_0 followed by the positive constant scaling
R^-2. The associated path distance is proved equal to R^-1 times the
original ambient path distance between the actual rescaled points. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def coordinateMetric (m : ℕ) (R : ℝ) (hR : R ≠ 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    (Cartesian.riemannianMetric 0 m).pullback (rescalingDiffeomorph m R hR)
      (by simpa using (rescalingDiffeomorph m R hR).contMDiff)
      (fun q => (rescalingDiffeomorph_isInvertible hR q).injective)

 theorem coordinateMetric_inner {m : ℕ} {R : ℝ} (hR : R ≠ 0) (q : Reduced.Space m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
    (coordinateMetric m R hR).inner q u v=
      Cartesian.metricTensor (rescaling m R q)
        (rescaling m R (NormedSpace.fromTangentSpace q u))
        (rescaling m R (NormedSpace.fromTangentSpace q v)) := by
  have hcoords (w : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
      NormedSpace.fromTangentSpace (rescaling m R q)
        (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (rescalingDiffeomorph m R hR) q w)=
          rescaling m R (NormedSpace.fromTangentSpace q w) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (rescaling m R) q (NormedSpace.fromTangentSpace q w)=_
    rw [(rescaling m R).hasFDerivAt.fderiv]
  rw [coordinateMetric,ContMDiffRiemannianMetric.pullback_inner,Cartesian.riemannianMetric_inner]
  change Cartesian.metricTensor (rescaling m R q)
    (NormedSpace.fromTangentSpace (rescaling m R q)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (rescalingDiffeomorph m R hR) q u))
    (NormedSpace.fromTangentSpace (rescaling m R q)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (rescalingDiffeomorph m R hR) q v))=_
  rw [hcoords,hcoords]

 def rescaledMetric (m : ℕ) (R : ℝ) (hR : 0 < R) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    MetricScaling.rescale (coordinateMetric m R hR.ne') (R⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hR))

 theorem rescaledMetric_inner {m : ℕ} {R : ℝ} (hR : 0 < R) (q : Reduced.Space m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
    (rescaledMetric m R hR).inner q u v=
      rescaledTensor m R q (NormedSpace.fromTangentSpace q u) (NormedSpace.fromTangentSpace q v) := by
  rw [rescaledMetric,MetricScaling.rescale_inner,coordinateMetric_inner]
  rfl

 @[instance_reducible] def rescaledBundle (m : ℕ) (R : ℝ) (hR : 0 < R) :
    RiemannianBundle (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    ⟨(rescaledMetric m R hR).toRiemannianMetric⟩

 @[instance_reducible] def rescaledMetricSpace (m : ℕ) (R : ℝ) (hR : 0 < R) : MetricSpace (Reduced.Space m) :=
    Geometry.pathMetric (rescaledMetric m R hR)

 theorem rescaledMetricSpace_topology (m : ℕ) (R : ℝ) (hR : 0 < R) :
    (rescaledMetricSpace m R hR).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (Reduced.Space m)) := rfl

 theorem rescaledMetricSpace_isRiemannian (m : ℕ) (R : ℝ) (hR : 0 < R) :
    letI := rescaledBundle m R hR
    letI : PseudoEMetricSpace (Reduced.Space m) := (rescaledMetricSpace m R hR).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (Reduced.Space m) :=
    Geometry.pathMetric_isRiemannian (rescaledMetric m R hR)

 theorem coordinateMetric_intrinsicEDist {m : ℕ} {R : ℝ} (hR : R ≠ 0) (x y : Reduced.Space m) :
    MetricScaling.intrinsicEDist (coordinateMetric m R hR) x y=
      MetricScaling.intrinsicEDist (Cartesian.riemannianMetric 0 m) (rescaling m R x) (rescaling m R y) := by
  have h := @TauCeti.RiemannianIsometry.riemannianEDist_eq
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (Reduced.Space m) _ _ ⟨(coordinateMetric m R hR).toRiemannianMetric⟩
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (Reduced.Space m) _ _ (Cartesian.cartesianRiemannianBundle 0 m)
    ((Cartesian.riemannianMetric 0 m).pullbackRiemannianIsometry
      (rescalingDiffeomorph m R hR) (by simpa using (rescalingDiffeomorph m R hR).contMDiff)
      (fun q => (rescalingDiffeomorph_isInvertible hR q).injective)) x y
  simpa only [MetricScaling.intrinsicEDist,coordinateMetric,
    ContMDiffRiemannianMetric.coe_pullbackRiemannianIsometry,rescalingDiffeomorph_apply] using h.symm

 theorem rescaledMetricSpace_edist {m : ℕ} {R : ℝ} (hR : 0 < R) (x y : Reduced.Space m) :
    @edist (Reduced.Space m) (rescaledMetricSpace m R hR).toEDist x y=
      ENNReal.ofReal R⁻¹*@edist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toEDist
        (rescaling m R x) (rescaling m R y) := by
  change MetricScaling.intrinsicEDist (rescaledMetric m R hR) x y=_
  rw [rescaledMetric,MetricScaling.intrinsicEDist_rescale_sq _ (inv_pos.mpr hR),coordinateMetric_intrinsicEDist]
  rfl

 theorem rescaledMetricSpace_dist {m : ℕ} {R : ℝ} (hR : 0 < R) (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist x y=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (rescaling m R x) (rescaling m R y)/R := by
  have h := rescaledMetricSpace_edist hR x y
  rw [@edist_dist (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace,
    @edist_dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)] at h
  have hrhs : 0≤@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
      (rescaling m R x) (rescaling m R y)/R :=
    div_nonneg (@dist_nonneg (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace _ _) hR.le
  have he : ENNReal.ofReal (@dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist x y)=
      ENNReal.ofReal (@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (rescaling m R x) (rescaling m R y)/R) := by
    simpa only [div_eq_mul_inv,mul_comm] using h
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff hrhs).mp he.le)
    ((ENNReal.ofReal_le_ofReal_iff
      (@dist_nonneg (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace x y)).mp he.symm.le)

#print axioms coordinateMetric_inner
#print axioms rescaledMetric_inner
#print axioms rescaledMetricSpace_isRiemannian
#print axioms coordinateMetric_intrinsicEDist
#print axioms rescaledMetricSpace_edist
#print axioms rescaledMetricSpace_dist

end
end RicciVerification.Blowdown