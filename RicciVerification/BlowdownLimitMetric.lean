module

public import RicciVerification.BlowdownLimitCoordinates
public import RicciVerification.BlowdownTensorLimit
public import RicciVerification.MetricProductSupplied
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-! The actual limiting smooth tensor on the paper's positive radial base.
It is the genuine pullback of Euclidean times Grushin and its full bilinear
form is proved equal to the original limitTensor. No distance or convergence
identity is included as a hypothesis. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 def positiveCoordinatesDerivative (m : ℕ) :
    (ℝ × Cartesian.GroupCoordinates m) →L[ℝ] (Horizontal m × (ℝ × ℝ)) :=
    ((horizontalProjection m).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ _ _).prod
        ((centralProjection m).comp (ContinuousLinearMap.snd ℝ _ _)))

 theorem positiveCoordinates_mfderiv {m : ℕ} (q : Cartesian.WarpedBase m)
    (v : TangentSpace (Cartesian.warpedBaseModel m) q) :
    mfderiv (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
      (positiveCoordinates m) q v=positiveCoordinatesDerivative m v := by
  have hH : MDifferentiableAt (Cartesian.warpedBaseModel m) 𝓘(ℝ,Horizontal m)
      (fun q : Cartesian.WarpedBase m => horizontalProjection m q.2) q :=
    ((horizontalProjection m).contDiff.contMDiff.comp contMDiff_snd (n := 1)).mdifferentiableAt one_ne_zero
  have hR : MDifferentiableAt (Cartesian.warpedBaseModel m) 𝓘(ℝ,ℝ)
      (fun q : Cartesian.WarpedBase m => q.1) q := mdifferentiableAt_fst
  have hZ : MDifferentiableAt (Cartesian.warpedBaseModel m) 𝓘(ℝ,ℝ)
      (fun q : Cartesian.WarpedBase m => centralProjection m q.2) q :=
    ((centralProjection m).contDiff.contMDiff.comp contMDiff_snd (n := 1)).mdifferentiableAt one_ne_zero
  have hHv : mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Horizontal m)
      (fun q : Cartesian.WarpedBase m => horizontalProjection m q.2) q v=horizontalProjection m v.2 := by
    change mvfderiv (Cartesian.warpedBaseModel m)
      ((horizontalProjection m : Cartesian.GroupCoordinates m → Horizontal m) ∘
        (Prod.snd : Cartesian.WarpedBase m → Cartesian.GroupCoordinates m)) q v=_
    dsimp only [Cartesian.warpedBaseModel,TangentSpace] at v ⊢
    erw [(horizontalProjection m).mvfderiv_comp_apply mdifferentiableAt_snd v]
    change horizontalProjection m (mfderiv (Cartesian.warpedBaseModel m)
      𝓘(ℝ,Cartesian.GroupCoordinates m) (Prod.snd : Cartesian.WarpedBase m → Cartesian.GroupCoordinates m) q v)=_
    erw [mfderiv_snd]
    rfl
  have hZv : mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,ℝ)
      (fun q : Cartesian.WarpedBase m => centralProjection m q.2) q v=centralProjection m v.2 := by
    change mvfderiv (Cartesian.warpedBaseModel m)
      ((centralProjection m : Cartesian.GroupCoordinates m → ℝ) ∘
        (Prod.snd : Cartesian.WarpedBase m → Cartesian.GroupCoordinates m)) q v=_
    dsimp only [Cartesian.warpedBaseModel,TangentSpace] at v ⊢
    erw [(centralProjection m).mvfderiv_comp_apply mdifferentiableAt_snd v]
    change centralProjection m (mfderiv (Cartesian.warpedBaseModel m)
      𝓘(ℝ,Cartesian.GroupCoordinates m) (Prod.snd : Cartesian.WarpedBase m → Cartesian.GroupCoordinates m) q v)=_
    erw [mfderiv_snd]
    rfl
  change mfderiv (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
    (fun q : Cartesian.WarpedBase m => (horizontalProjection m q.2,(q.1,centralProjection m q.2))) q v=_
  rw [mfderiv_prodMk hH (hR.prodMk hZ)]
  change (mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Horizontal m)
    (fun q : Cartesian.WarpedBase m => horizontalProjection m q.2) q v,
    mfderiv (Cartesian.warpedBaseModel m) Grushin.model
      (fun q : Cartesian.WarpedBase m => (q.1,centralProjection m q.2)) q v)=_
  rw [hHv,mfderiv_prodMk hR hZ,mfderiv_fst]
  change (horizontalProjection m v.2,(v.1,mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,ℝ)
    (fun q : Cartesian.WarpedBase m => centralProjection m q.2) q v))=_
  rw [hZv]
  rfl

 def productLimitRiemannianMetric (m : ℕ) :
    ContMDiffRiemannianMetric ((𝓘(ℝ,Horizontal m)).prod Grushin.model) ∞
      (Horizontal m × (ℝ × ℝ))
      (fun q : Horizontal m × Grushin.PositiveSpace =>
        TangentSpace ((𝓘(ℝ,Horizontal m)).prod Grushin.model) q) :=
    (Geometry.euclideanSmoothMetric (Horizontal m)).prodTangentSpace Grushin.riemannianMetric

 theorem positiveCoordinates_smooth (m : ℕ) :
    ContMDiff (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
      (∞+1) (positiveCoordinatesDiffeomorph m) := by
  simpa using (positiveCoordinatesDiffeomorph m).contMDiff

 theorem positiveCoordinates_invertible (m : ℕ) (q : Cartesian.WarpedBase m) :
    (mfderiv (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
      (positiveCoordinatesDiffeomorph m) q).IsInvertible :=
    (positiveCoordinatesDiffeomorph m).isInvertible_mfderiv (by simp)

 def positiveLimitRiemannianMetric (m : ℕ) :
    ContMDiffRiemannianMetric (Cartesian.warpedBaseModel m) ∞ (ℝ × Cartesian.GroupCoordinates m)
      (fun q : Cartesian.WarpedBase m => TangentSpace (Cartesian.warpedBaseModel m) q) :=
    (productLimitRiemannianMetric m).pullback (positiveCoordinatesDiffeomorph m)
      (positiveCoordinates_smooth m) (fun q => (positiveCoordinates_invertible m q).injective)

 theorem positiveLimitRiemannianMetric_inner {m : ℕ} (q : Cartesian.WarpedBase m)
    (v w : TangentSpace (Cartesian.warpedBaseModel m) q) :
    (positiveLimitRiemannianMetric m).inner q v w =
      limitTensor m (Cartesian.warpedBaseToReduced q)
        (Cartesian.warpedBaseLinear m v) (Cartesian.warpedBaseLinear m w) := by
  rw [positiveLimitRiemannianMetric,ContMDiffRiemannianMetric.pullback_inner]
  change (productLimitRiemannianMetric m).inner (positiveCoordinates m q)
    (mfderiv (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
      (positiveCoordinates m) q v)
    (mfderiv (Cartesian.warpedBaseModel m) ((𝓘(ℝ,Horizontal m)).prod Grushin.model)
      (positiveCoordinates m) q w)=_
  rw [positiveCoordinates_mfderiv,positiveCoordinates_mfderiv,
    productLimitRiemannianMetric,ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [positiveCoordinatesDerivative,tangentSpaceProdEquiv_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]
  rw [Geometry.euclideanSmoothMetric,ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.riemannianMetricVectorSpace_inner,Grushin.riemannianMetric_inner]
  change inner ℝ (horizontalLinear m (v.2.1,v.2.2.1)) (horizontalLinear m (w.2.1,w.2.2.1))+
    (v.1*w.1+(q.1 : ℝ)⁻¹^2*(v.2.2.2*w.2.2.2))=_
  rw [horizontalLinear_inner,limitTensor_apply]
  change ((∑ i,v.2.1 i*w.2.1 i)+∑ i,v.2.2.1 i*w.2.2.1 i)+
    (v.1*w.1+(q.1 : ℝ)⁻¹^2*(v.2.2.2*w.2.2.2))=
      v.1*w.1+((∑ i,v.2.1 i*w.2.1 i)+∑ i,v.2.2.1 i*w.2.2.1 i)+
        (q.1 : ℝ)⁻¹^2*(v.2.2.2*w.2.2.2)
  ring

#print axioms positiveCoordinates_mfderiv
#print axioms positiveLimitRiemannianMetric_inner
end
end RicciVerification.Blowdown
