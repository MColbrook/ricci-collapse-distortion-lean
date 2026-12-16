module

public import RicciVerification.MovingBlowdownRescaling
public import RicciVerification.BlowdownRescaledMetric

/-! Genuine moving-centered smooth metrics: actual pullback of the paper
radial--Heisenberg metric by the proved affine diffeomorphism, followed
by R^-2 scaling. Its path distance is derived from the genuine pullback
isometry and equals original ambient distance divided by R. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def movingTensor (m : ℕ) (r R : ℝ) (q : Reduced.Space m) :
    Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    R⁻¹^2 • (Cartesian.metricTensor (movingChart m r R q)).bilinearComp (movingLinear m r R) (movingLinear m r R)

 def movingCoordinateMetric (m : ℕ) (r R : ℝ) (hR : R≠0) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    (Cartesian.riemannianMetric 0 m).pullback (movingDiffeomorph m r R hR)
      (by simpa using (movingDiffeomorph m r R hR).contMDiff)
      (fun q => (movingDiffeomorph_isInvertible hR r q).injective)

 theorem movingCoordinateMetric_inner {m : ℕ} {r R : ℝ} (hR : R≠0) (q : Reduced.Space m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
    (movingCoordinateMetric m r R hR).inner q u v=
      Cartesian.metricTensor (movingChart m r R q)
        (movingLinear m r R (NormedSpace.fromTangentSpace q u))
        (movingLinear m r R (NormedSpace.fromTangentSpace q v)) := by
  have hcoords (w : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
      NormedSpace.fromTangentSpace (movingChart m r R q)
        (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (movingDiffeomorph m r R hR) q w)=
          movingLinear m r R (NormedSpace.fromTangentSpace q w) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (movingChart m r R) q (NormedSpace.fromTangentSpace q w)=_
    rw [(movingChart_hasFDerivAt r R q).fderiv]
  rw [movingCoordinateMetric,ContMDiffRiemannianMetric.pullback_inner,Cartesian.riemannianMetric_inner]
  change Cartesian.metricTensor (movingChart m r R q)
    (NormedSpace.fromTangentSpace (movingChart m r R q)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (movingDiffeomorph m r R hR) q u))
    (NormedSpace.fromTangentSpace (movingChart m r R q)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (movingDiffeomorph m r R hR) q v))=_
  rw [hcoords,hcoords]

 def movingMetric (m : ℕ) (r R : ℝ) (hR : 0<R) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    MetricScaling.rescale (movingCoordinateMetric m r R hR.ne') (R⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hR))

 theorem movingMetric_inner {m : ℕ} {r R : ℝ} (hR : 0<R) (q : Reduced.Space m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
    (movingMetric m r R hR).inner q u v=
      movingTensor m r R q (NormedSpace.fromTangentSpace q u) (NormedSpace.fromTangentSpace q v) := by
  rw [movingMetric,MetricScaling.rescale_inner,movingCoordinateMetric_inner]
  rfl

 @[instance_reducible] def movingBundle (m : ℕ) (r R : ℝ) (hR : 0<R) :
    RiemannianBundle (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    ⟨(movingMetric m r R hR).toRiemannianMetric⟩

 @[instance_reducible] def movingMetricSpace (m : ℕ) (r R : ℝ) (hR : 0<R) : MetricSpace (Reduced.Space m) :=
    Geometry.pathMetric (movingMetric m r R hR)

 theorem movingMetricSpace_topology (m : ℕ) (r R : ℝ) (hR : 0<R) :
    (movingMetricSpace m r R hR).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (Reduced.Space m)) := rfl

 theorem movingMetricSpace_isRiemannian (m : ℕ) (r R : ℝ) (hR : 0<R) :
    letI := movingBundle m r R hR
    letI : PseudoEMetricSpace (Reduced.Space m) := (movingMetricSpace m r R hR).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (Reduced.Space m) :=
    Geometry.pathMetric_isRiemannian (movingMetric m r R hR)

 theorem movingCoordinateMetric_intrinsicEDist {m : ℕ} {r R : ℝ} (hR : R≠0) (x y : Reduced.Space m) :
    MetricScaling.intrinsicEDist (movingCoordinateMetric m r R hR) x y=
      MetricScaling.intrinsicEDist (Cartesian.riemannianMetric 0 m) (movingChart m r R x) (movingChart m r R y) := by
  have h := @TauCeti.RiemannianIsometry.riemannianEDist_eq
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (Reduced.Space m) _ _ ⟨(movingCoordinateMetric m r R hR).toRiemannianMetric⟩
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (Reduced.Space m) _ _ (Cartesian.cartesianRiemannianBundle 0 m)
    ((Cartesian.riemannianMetric 0 m).pullbackRiemannianIsometry
      (movingDiffeomorph m r R hR) (by simpa using (movingDiffeomorph m r R hR).contMDiff)
      (fun q => (movingDiffeomorph_isInvertible hR r q).injective)) x y
  simpa only [MetricScaling.intrinsicEDist,movingCoordinateMetric,
    ContMDiffRiemannianMetric.coe_pullbackRiemannianIsometry,movingDiffeomorph_apply] using h.symm

 theorem movingMetricSpace_edist {m : ℕ} {r R : ℝ} (hR : 0<R) (x y : Reduced.Space m) :
    @edist (Reduced.Space m) (movingMetricSpace m r R hR).toEDist x y=
      ENNReal.ofReal R⁻¹*@edist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toEDist
        (movingChart m r R x) (movingChart m r R y) := by
  change MetricScaling.intrinsicEDist (movingMetric m r R hR) x y=_
  rw [movingMetric,MetricScaling.intrinsicEDist_rescale_sq _ (inv_pos.mpr hR),movingCoordinateMetric_intrinsicEDist]
  rfl

 theorem movingMetricSpace_dist {m : ℕ} {r R : ℝ} (hR : 0<R) (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (movingMetricSpace m r R hR).toDist x y=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (movingChart m r R x) (movingChart m r R y)/R := by
  have h := movingMetricSpace_edist (r := r) hR x y
  rw [@edist_dist (Reduced.Space m) (movingMetricSpace m r R hR).toPseudoMetricSpace,
    @edist_dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)] at h
  have hn : 0≤@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
      (movingChart m r R x) (movingChart m r R y)/R :=
    div_nonneg (@dist_nonneg (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace _ _) hR.le
  have he : ENNReal.ofReal (@dist (Reduced.Space m) (movingMetricSpace m r R hR).toDist x y)=
      ENNReal.ofReal (@dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (movingChart m r R x) (movingChart m r R y)/R) := by
    simpa only [div_eq_mul_inv,mul_comm] using h
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff hn).mp he.le)
    ((ENNReal.ofReal_le_ofReal_iff (@dist_nonneg (Reduced.Space m)
      (movingMetricSpace m r R hR).toPseudoMetricSpace x y)).mp he.symm.le)

#print axioms movingCoordinateMetric_inner
#print axioms movingMetric_inner
#print axioms movingMetricSpace_isRiemannian
#print axioms movingCoordinateMetric_intrinsicEDist
#print axioms movingMetricSpace_edist
#print axioms movingMetricSpace_dist
end
end RicciVerification.Blowdown
