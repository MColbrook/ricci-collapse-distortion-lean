module

public import RicciVerification.BlowdownRadialDistance
public import RicciVerification.WarpedMetric
public import RicciVerification.MetricPathPresentation
public import Mathlib.Analysis.Normed.Module.Connected

/-! Genuine length-decreasing smooth projections into the positive radial
base with its own Riemannian path metric. The target metric is the actual
pullback of the original radial--Heisenberg metric. Its open-half-space
path distance is not assumed to equal an ambient restriction. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem positiveRadii_connected : ConnectedSpace Cartesian.positiveRadii := by
  change ConnectedSpace (Set.Ioi (0 : ℝ))
  exact isConnected_iff_connectedSpace.mp ⟨⟨1,by norm_num⟩,isPreconnected_Ioi⟩

 @[instance_reducible] def positiveBaseMetric (m : ℕ) : MetricSpace (Cartesian.WarpedBase m) :=
    letI : ConnectedSpace Cartesian.positiveRadii := positiveRadii_connected
    Geometry.pathMetric (Cartesian.warpedBaseMetric m)

 theorem positiveBaseMetric_topology (m : ℕ) :
    (positiveBaseMetric m).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (Cartesian.WarpedBase m)) := rfl

 theorem positiveBaseMetric_isRiemannian (m : ℕ) :
    letI := Cartesian.warpedBaseRiemannianBundle m
    letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toPseudoEMetricSpace
    IsRiemannianManifold (Cartesian.warpedBaseModel m) (Cartesian.WarpedBase m) := by
  letI : ConnectedSpace Cartesian.positiveRadii := positiveRadii_connected
  exact Geometry.pathMetric_isRiemannian (Cartesian.warpedBaseMetric m)

 def regularizedBaseMap {p m : ℕ} (ε : ℝ) (hε : 0 < ε) (q : Cartesian.Space p m) : Cartesian.WarpedBase m :=
    (⟨Cartesian.smoothRadius ε q,Real.sqrt_pos.mpr
      (hε.trans_le (le_add_of_nonneg_right (Cartesian.radiusSquared_nonneg q)))⟩,q.2)

 theorem regularizedBaseMap_contMDiff {p m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContMDiff 𝓘(ℝ,Cartesian.Space p m) (Cartesian.warpedBaseModel m) ∞ (@regularizedBaseMap p m ε hε) := by
  have hN : ContDiff ℝ ∞ (@Cartesian.smoothRadius p m ε) := by
    apply (contDiff_const.add (Cartesian.radiusSquared_contDiff p m)).sqrt
    intro q
    have hs := Cartesian.radiusSquared_nonneg q
    positivity
  have hR : ContMDiff 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,ℝ) ∞
      (fun q : Cartesian.Space p m => (@regularizedBaseMap p m ε hε q).1) := by
    apply (ContMDiff.subtypeVal_comp_iff Cartesian.positiveRadii _).mp
    exact hN.contMDiff
  have hH : ContMDiff 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Cartesian.GroupCoordinates m) ∞
      (fun q : Cartesian.Space p m => q.2) :=
    (ContinuousLinearMap.snd ℝ (Fin (p+1) → ℝ) (Cartesian.GroupCoordinates m)).contMDiff (n := ∞)
  exact hR.prodMk hH

 theorem regularizedBaseMap_comp {p m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Cartesian.warpedBaseToReduced ∘ (@regularizedBaseMap p m ε hε)=regularizedMap ε := rfl

 theorem regularizedBaseMap_native_bound {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (q : Cartesian.Space p m) :
    letI := Cartesian.cartesianRiemannianBundle p m
    letI := Cartesian.warpedBaseRiemannianBundle m
    ∀ u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q,
      ‖mfderiv 𝓘(ℝ,Cartesian.Space p m) (Cartesian.warpedBaseModel m)
        (regularizedBaseMap ε hε) q u‖≤‖u‖ := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  letI := Cartesian.warpedBaseRiemannianBundle m
  intro u
  have hIso := Cartesian.warpedBaseToReduced_isLocalRiemannianIsometry m
  have hF : ContMDiff 𝓘(ℝ,Cartesian.Space p m) (Cartesian.warpedBaseModel m) 1
      (@regularizedBaseMap p m ε hε) := (regularizedBaseMap_contMDiff hε).of_le (by simp)
  have hG : ContMDiff (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) 1
      (@Cartesian.warpedBaseToReduced m) := (Cartesian.warpedBaseToReduced_contMDiff m).of_le (by simp)
  rw [←hIso.norm_mfderiv (regularizedBaseMap ε hε q)
    (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Cartesian.warpedBaseModel m) (regularizedBaseMap ε hε) q u)]
  rw [←mfderiv_comp_apply q (hG.mdifferentiableAt one_ne_zero) (hF.mdifferentiableAt one_ne_zero),
    regularizedBaseMap_comp hε]
  exact regularizedMap_native_norm_bound hε q u

 /-- Actual positive-base path distance, with no ambient restriction shortcut. -/
 theorem regularizedBaseMap_dist_le {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (x y : Cartesian.Space p m) :
    @dist (Cartesian.WarpedBase m) (positiveBaseMetric m).toDist
        (regularizedBaseMap ε hε x) (regularizedBaseMap ε hε y)≤
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Cartesian.warpedBaseRiemannianBundle m
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : MetricSpace (Cartesian.WarpedBase m) := positiveBaseMetric m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoMetricSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Cartesian.WarpedBase m) := (positiveBaseMetric m).toPseudoEMetricSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : Dist (Cartesian.WarpedBase m) := (positiveBaseMetric m).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  letI : EDist (Cartesian.WarpedBase m) := (positiveBaseMetric m).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    Cartesian.cartesianMetricSpace_isRiemannian p m
  letI : IsRiemannianManifold (Cartesian.warpedBaseModel m) (Cartesian.WarpedBase m) :=
    positiveBaseMetric_isRiemannian m
  have hf : ContMDiff 𝓘(ℝ,Cartesian.Space p m) (Cartesian.warpedBaseModel m) 1
      (@regularizedBaseMap p m ε hε) := (regularizedBaseMap_contMDiff hε).of_le (by simp)
  have hLip : LipschitzWith 1 (@regularizedBaseMap p m ε hε) := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (I := 𝓘(ℝ,Cartesian.Space p m)) (J := Cartesian.warpedBaseModel m) hf one_ne_zero
    intro q u
    simpa only [NNReal.coe_one,one_mul] using regularizedBaseMap_native_bound hε q u
  simpa only [NNReal.coe_one,one_mul] using hLip.dist_le_mul x y

#print axioms positiveBaseMetric_isRiemannian
#print axioms regularizedBaseMap_contMDiff
#print axioms regularizedBaseMap_native_bound
#print axioms regularizedBaseMap_dist_le

end
end RicciVerification.Blowdown
