module

public import RicciVerification.RadialTransform
public import RicciVerification.MetricPathPresentation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import Mathlib.Analysis.Normed.Module.Connected

/-! Genuine intrinsic path metrics on the positive truncated radial base.
The pullback metric and topology are explicit. Smooth length-decreasing
radial clamps prove the reverse distance comparison with the full source,
so intrinsic distance equality is not assumed from the local isometry. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def truncatedRegion (δ : ℝ) (m : ℕ) : TopologicalSpace.Opens (Reduced.Space m) :=
    ⟨{q | δ<Reduced.radial q},isOpen_lt continuous_const (Cartesian.du 0 m 0).continuous⟩
 abbrev TruncatedBase (δ : ℝ) (m : ℕ) := truncatedRegion δ m

 theorem truncatedRegion_connected (δ : ℝ) (m : ℕ) : ConnectedSpace (TruncatedBase δ m) := by
  have hc : Convex ℝ {q : Reduced.Space m | δ<Reduced.radial q} :=
    (convex_Ioi δ).linear_preimage (Cartesian.du 0 m 0).toLinearMap
  apply isConnected_iff_connectedSpace.mp
  refine ⟨?_,hc.isPreconnected⟩
  refine ⟨((fun _ => δ+1),(0,(0,0))),?_⟩
  change δ<δ+1
  linarith

local instance (δ : ℝ) (m : ℕ) : ConnectedSpace (TruncatedBase δ m) := truncatedRegion_connected δ m

 theorem truncated_inclusion_isInvertible {δ : ℝ} {m : ℕ} (a : TruncatedBase δ m) :
    (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m)
      (Subtype.val : TruncatedBase δ m → Reduced.Space m) a).IsInvertible :=
    ⟨tangentSpaceOpenEquiv a,(mfderiv_subtype_val a).symm⟩

 def truncatedMetric (δ : ℝ) (m : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ,Reduced.Space m) ∞ (Reduced.Space m)
      (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    (Cartesian.riemannianMetric 0 m).pullback Subtype.val
      (by simpa using (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞)))
      (fun a => (truncated_inclusion_isInvertible a).injective)

 @[instance_reducible] def truncatedBundle (δ : ℝ) (m : ℕ) :
    RiemannianBundle (fun a : TruncatedBase δ m => TangentSpace 𝓘(ℝ,Reduced.Space m) a) :=
    ⟨(truncatedMetric δ m).toRiemannianMetric⟩

 @[instance_reducible] def truncatedMetricSpace (δ : ℝ) (m : ℕ) : MetricSpace (TruncatedBase δ m) :=
    Geometry.pathMetric (truncatedMetric δ m)

 theorem truncatedMetricSpace_topology (δ : ℝ) (m : ℕ) :
    (truncatedMetricSpace δ m).toUniformSpace.toTopologicalSpace=
      (inferInstance : TopologicalSpace (TruncatedBase δ m)) := rfl

 theorem truncatedMetricSpace_isRiemannian (δ : ℝ) (m : ℕ) :
    letI := truncatedBundle δ m
    letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toPseudoEMetricSpace
    IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) :=
    Geometry.pathMetric_isRiemannian (truncatedMetric δ m)

 theorem truncated_inclusion_isLocalRiemannianIsometry (δ : ℝ) (m : ℕ) :
    letI := truncatedBundle δ m
    letI := Cartesian.cartesianRiemannianBundle 0 m
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m)
      (Subtype.val : TruncatedBase δ m → Reduced.Space m) :=
    (Cartesian.riemannianMetric 0 m).isLocalRiemannianIsometry_pullback_of_isInvertible
      (by simpa using (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞)))
      truncated_inclusion_isInvertible

 def softTruncatedMap {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (q : Reduced.Space m) : TruncatedBase δ m :=
    ⟨softRadialClamp ε δ q,RadialSmoothing.clampRadius_gt_delta hε hδ (Reduced.radial q)⟩

 theorem softTruncatedMap_contMDiff {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) ∞ (@softTruncatedMap m ε δ hε hδ) := by
  apply (ContMDiff.subtypeVal_comp_iff (truncatedRegion δ m) _).mp
  exact (softRadialClamp_contDiff hε hδ).contMDiff

 theorem softTruncatedMap_comp {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (Subtype.val : TruncatedBase δ m → Reduced.Space m) ∘ softTruncatedMap hε hδ=
      softRadialClamp ε δ := rfl

 theorem softTruncatedMap_native_bound {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (q : Reduced.Space m) :
    letI := truncatedBundle δ m
    letI := Cartesian.cartesianRiemannianBundle 0 m
    ∀ u : TangentSpace 𝓘(ℝ,Reduced.Space m) q,
      ‖mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (softTruncatedMap hε hδ) q u‖≤‖u‖ := by
  letI := truncatedBundle δ m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  intro u
  have hIso := truncated_inclusion_isLocalRiemannianIsometry δ m
  have hF := (softTruncatedMap_contMDiff hε hδ).mdifferentiableAt (x := q) (by simp)
  have hG := (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞)).mdifferentiableAt
    (x := softTruncatedMap hε hδ q) (by simp)
  rw [←hIso.norm_mfderiv (softTruncatedMap hε hδ q)
    (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (softTruncatedMap hε hδ) q u)]
  rw [←mfderiv_comp_apply q hG hF,softTruncatedMap_comp hε hδ]
  exact Geometry.cartesianMap_native_bound (softRadialClamp ε δ) (softRadialClamp_tensor_bound hε hδ) q u

 theorem softTruncatedMap_dist_le {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (x y : Reduced.Space m) :
    @dist (TruncatedBase δ m) (truncatedMetricSpace δ m).toDist
      (softTruncatedMap hε hδ x) (softTruncatedMap hε hδ y)≤
        @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y := by
  letI := truncatedBundle δ m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  letI : MetricSpace (TruncatedBase δ m) := truncatedMetricSpace δ m
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toPseudoMetricSpace
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (TruncatedBase δ m) := (truncatedMetricSpace δ m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
  letI : Dist (TruncatedBase δ m) := (truncatedMetricSpace δ m).toDist
  letI : Dist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toDist
  letI : EDist (TruncatedBase δ m) := (truncatedMetricSpace δ m).toEDist
  letI : EDist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (TruncatedBase δ m) := truncatedMetricSpace_isRiemannian δ m
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (Reduced.Space m) := Cartesian.cartesianMetricSpace_isRiemannian 0 m
  have hLip : LipschitzWith 1 (@softTruncatedMap m ε δ hε hδ) := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (I := 𝓘(ℝ,Reduced.Space m)) (J := 𝓘(ℝ,Reduced.Space m))
      ((softTruncatedMap_contMDiff hε hδ).of_le (by simp)) one_ne_zero
    intro q u
    simpa only [NNReal.coe_one,one_mul] using softTruncatedMap_native_bound hε hδ q u
  simpa only [NNReal.coe_one,one_mul] using hLip.dist_le_mul x y

#print axioms truncatedRegion_connected
#print axioms truncatedMetric
#print axioms truncatedMetricSpace_isRiemannian
#print axioms truncated_inclusion_isLocalRiemannianIsometry
#print axioms softTruncatedMap_native_bound
#print axioms softTruncatedMap_dist_le

end
end RicciVerification.Blowdown