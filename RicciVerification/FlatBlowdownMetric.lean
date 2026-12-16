module

public import RicciVerification.FlatBlowdownCoordinates
public import RicciVerification.MetricProductSupplied
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-! Genuine Euclidean limiting metric on the moving Cartesian base.
It is the actual smooth pullback of literal standard R^(2m+2) through
the proved coordinate equivalence. Its path distance, original topology,
properness and completeness are established from the actual isometry. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff ENNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def flatDiffeomorph (m : ℕ) : Reduced.Space m ≃ₘ[ℝ] FlatSpace m := (flatCoordinates m).toDiffeomorph

 theorem flatDiffeomorph_smooth (m : ℕ) :
    ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,FlatSpace m) ((∞ : ℕ∞ω)+1) (flatDiffeomorph m) := by
  simpa using (flatDiffeomorph m).contMDiff

 theorem flatDiffeomorph_invertible (m : ℕ) (q : Reduced.Space m) :
    (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,FlatSpace m) (flatDiffeomorph m) q).IsInvertible :=
    (flatDiffeomorph m).isInvertible_mfderiv (x := q) (by simp)

 def flatRiemannianMetric (m : ℕ) := (Geometry.euclideanSmoothMetric (FlatSpace m)).pullback
    (flatDiffeomorph m) (flatDiffeomorph_smooth m) (fun q => (flatDiffeomorph_invertible m q).injective)

 theorem flatRiemannianMetric_inner {m : ℕ} (q : Reduced.Space m)
    (u v : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
    (flatRiemannianMetric m).inner q u v=
      flatTensor m (NormedSpace.fromTangentSpace q u) (NormedSpace.fromTangentSpace q v) := by
  have hcoords (w : TangentSpace 𝓘(ℝ,Reduced.Space m) q) :
      NormedSpace.fromTangentSpace (flatCoordinates m q)
        (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,FlatSpace m) (flatDiffeomorph m) q w)=
          flatCoordinates m (NormedSpace.fromTangentSpace q w) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (flatCoordinates m) q (NormedSpace.fromTangentSpace q w)=_
    rw [(flatCoordinates m).hasFDerivAt.fderiv]
    rfl
  rw [flatRiemannianMetric,ContMDiffRiemannianMetric.pullback_inner]
  simp only [Geometry.euclideanSmoothMetric,ContMDiffRiemannianMetric.ofLE_inner]
  simp only [flatDiffeomorph,ContinuousLinearEquiv.coe_toDiffeomorph] at hcoords ⊢
  change inner ℝ
    (NormedSpace.fromTangentSpace (flatCoordinates m q)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,FlatSpace m) (flatCoordinates m) q u))
    (NormedSpace.fromTangentSpace (flatCoordinates m q)
      (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,FlatSpace m) (flatCoordinates m) q v))=_
  rw [hcoords,hcoords]
  rfl

 @[instance_reducible] def flatBundle (m : ℕ) :
    RiemannianBundle (fun q : Reduced.Space m => TangentSpace 𝓘(ℝ,Reduced.Space m) q) :=
    ⟨(flatRiemannianMetric m).toRiemannianMetric⟩

 @[instance_reducible] def flatMetricSpace (m : ℕ) : MetricSpace (Reduced.Space m) :=
    (MetricSpace.induced (flatCoordinates m) (flatCoordinates m).injective
      (inferInstance : MetricSpace (FlatSpace m))).replaceTopology
      (flatCoordinates m).toHomeomorph.induced_eq.symm

 theorem flatMetricSpace_topology (m : ℕ) : (flatMetricSpace m).toUniformSpace.toTopologicalSpace=
    (inferInstance : TopologicalSpace (Reduced.Space m)) := rfl

 theorem flatMetricSpace_dist (m : ℕ) (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (flatMetricSpace m).toDist x y=dist (flatCoordinates m x) (flatCoordinates m y) := rfl

 theorem flatEuclidean_intrinsicEDist (m : ℕ) (x y : FlatSpace m) :
    MetricScaling.intrinsicEDist (Geometry.euclideanSmoothMetric (FlatSpace m)) x y=edist x y := by
  have hdiag (q : FlatSpace m) (v : TangentSpace 𝓘(ℝ,FlatSpace m) q) :
      (Geometry.euclideanSmoothMetric (FlatSpace m)).inner q v v=‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [Geometry.euclideanSmoothMetric,ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  have hd := TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul
    (g := Geometry.euclideanSmoothMetric (FlatSpace m)) (C := 1) one_ne_zero
    (fun q v => by simpa only [NNReal.coe_one,one_pow,one_mul] using hdiag q v) x y
  rw [ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq] at hd
  simp only [ENNReal.coe_one,one_mul] at hd
  exact hd.trans (IsRiemannianManifold.out (I := 𝓘(ℝ,FlatSpace m)) x y).symm

 theorem flatRiemannianMetric_intrinsicEDist (m : ℕ) (x y : Reduced.Space m) :
    MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y=edist (flatCoordinates m x) (flatCoordinates m y) := by
  have h := @TauCeti.RiemannianIsometry.riemannianEDist_eq
    (Reduced.Space m) _ _ (Reduced.Space m) _ 𝓘(ℝ,Reduced.Space m)
    (Reduced.Space m) _ _ (flatBundle m)
    (FlatSpace m) _ _ (FlatSpace m) _ 𝓘(ℝ,FlatSpace m)
    (FlatSpace m) _ _ ⟨(Geometry.euclideanSmoothMetric (FlatSpace m)).toRiemannianMetric⟩
    ((Geometry.euclideanSmoothMetric (FlatSpace m)).pullbackRiemannianIsometry
      (flatDiffeomorph m) (flatDiffeomorph_smooth m) (fun q => (flatDiffeomorph_invertible m q).injective)) x y
  have he : MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y=
      MetricScaling.intrinsicEDist (Geometry.euclideanSmoothMetric (FlatSpace m))
        (flatCoordinates m x) (flatCoordinates m y) := by
    simpa only [MetricScaling.intrinsicEDist,flatRiemannianMetric,
      ContMDiffRiemannianMetric.coe_pullbackRiemannianIsometry,flatDiffeomorph,
      ContinuousLinearEquiv.coe_toDiffeomorph] using h.symm
  exact he.trans (flatEuclidean_intrinsicEDist m _ _)

 theorem flatMetricSpace_edist_eq (m : ℕ) (x y : Reduced.Space m) :
    @edist (Reduced.Space m) (flatMetricSpace m).toEDist x y=
      MetricScaling.intrinsicEDist (flatRiemannianMetric m) x y :=
    (flatRiemannianMetric_intrinsicEDist m x y).symm

 theorem flatMetricSpace_isRiemannian (m : ℕ) :
    letI := flatBundle m
    letI : PseudoEMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (Reduced.Space m) := by
  letI := flatBundle m
  letI : PseudoEMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoEMetricSpace
  exact ⟨fun x y => flatMetricSpace_edist_eq m x y⟩

 theorem flatMetricSpace_closedBall_isCompact (m : ℕ) (x : Reduced.Space m) (T : ℝ) :
    IsCompact (@Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x T) := by
  have he : @Metric.closedBall (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace x T=
      (flatCoordinates m)⁻¹'(Metric.closedBall (flatCoordinates m x) T) := by
    ext q
    rfl
  rw [he]
  exact (flatCoordinates m).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

 theorem flatMetricSpace_proper (m : ℕ) : @ProperSpace (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace := by
  letI : PseudoMetricSpace (Reduced.Space m) := (flatMetricSpace m).toPseudoMetricSpace
  exact ⟨fun x T => flatMetricSpace_closedBall_isCompact m x T⟩

 theorem flatMetricSpace_complete (m : ℕ) : @CompleteSpace (Reduced.Space m) (flatMetricSpace m).toUniformSpace :=
    @complete_of_proper (Reduced.Space m) (flatMetricSpace m).toPseudoMetricSpace (flatMetricSpace_proper m)

#print axioms flatRiemannianMetric_inner
#print axioms flatEuclidean_intrinsicEDist
#print axioms flatRiemannianMetric_intrinsicEDist
#print axioms flatMetricSpace_isRiemannian
#print axioms flatMetricSpace_proper
#print axioms flatMetricSpace_complete
end
end RicciVerification.Blowdown
