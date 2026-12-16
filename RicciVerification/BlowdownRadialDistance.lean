module

public import RicciVerification.BlowdownRadialProjection
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! Actual global ambient distance contraction of radial projection.
The smooth approximants have proved full-tensor derivative bounds. The
canonical Riemannian derivative-to-distance theorem gives their genuine
ambient contraction; continuity then includes the nonsmooth true radius
at the axis. The target is the already constructed p=0 source metric,
not an assumed quotient or an independently prescribed distance. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem regularizedMap_native_norm_bound {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (q : Cartesian.Space p m) :
    letI := Cartesian.cartesianRiemannianBundle p m
    letI := Cartesian.cartesianRiemannianBundle 0 m
    ∀ u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) q,
      ‖mfderiv 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Reduced.Space m) (regularizedMap ε) q u‖≤‖u‖ := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  intro u
  let v := NormedSpace.fromTangentSpace q u
  let L := mfderiv 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Reduced.Space m) (regularizedMap ε) q
  have hcoords : NormedSpace.fromTangentSpace (regularizedMap ε q) (L u)=regularizedDerivative ε q v := by
    dsimp only [L,v]
    rw [mfderiv_eq_fderiv,(regularizedMap_hasFDerivAt hε q).fderiv]
    rfl
  have hs : Cartesian.metricTensor q v v=‖u‖^2 := by
    change (Cartesian.riemannianMetric p m).inner q u u=‖u‖^2
    exact real_inner_self_eq_norm_sq u
  have ht : Cartesian.metricTensor (regularizedMap ε q) (regularizedDerivative ε q v)
      (regularizedDerivative ε q v)=‖L u‖^2 := by
    rw [←hcoords]
    change (Cartesian.riemannianMetric 0 m).inner (regularizedMap ε q) (L u) (L u)=‖L u‖^2
    exact real_inner_self_eq_norm_sq (L u)
  have hb := regularizedMap_metric_le hε q v
  rw [hs,ht] at hb
  exact (sq_le_sq₀ (norm_nonneg (L u)) (norm_nonneg u)).mp hb

 theorem regularizedMap_dist_le {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (x y : Cartesian.Space p m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
        (regularizedMap ε x) (regularizedMap ε y)≤
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Cartesian.cartesianRiemannianBundle 0 m
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : Dist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  letI : EDist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    Cartesian.cartesianMetricSpace_isRiemannian p m
  letI : IsRiemannianManifold 𝓘(ℝ,Reduced.Space m) (Reduced.Space m) :=
    Cartesian.cartesianMetricSpace_isRiemannian 0 m
  have hf : ContMDiff 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Reduced.Space m) 1 (@regularizedMap p m ε) :=
    (regularizedMap_contDiff (p := p) (m := m) hε).contMDiff
  have hLip : LipschitzWith 1 (@regularizedMap p m ε) := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (I := 𝓘(ℝ,Cartesian.Space p m)) (J := 𝓘(ℝ,Reduced.Space m)) hf one_ne_zero
    intro q u
    simpa only [NNReal.coe_one,one_mul] using regularizedMap_native_norm_bound hε q u
  simpa only [NNReal.coe_one,one_mul] using hLip.dist_le_mul x y

 /-- True nonsmooth radial projection, defined also at every polar-axis point. -/
 def radialMap {p m : ℕ} (q : Cartesian.Space p m) : Reduced.Space m :=
    ((fun _ => Real.sqrt (Cartesian.radiusSquared q)),q.2)

 theorem regularizedMap_tendsto {p m : ℕ} (q : Cartesian.Space p m) :
    Tendsto (fun ε : ℝ => regularizedMap ε q) (𝓝 0) (𝓝 (radialMap q)) := by
  have hr : Tendsto (fun ε : ℝ => Cartesian.smoothRadius ε q) (𝓝 0)
      (𝓝 (Real.sqrt (Cartesian.radiusSquared q))) := by
    simpa only [Cartesian.smoothRadius,zero_add,id] using
      ((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).add_const (Cartesian.radiusSquared q)).sqrt
  unfold regularizedMap radialMap
  exact (tendsto_pi_nhds.mpr (fun _ : Fin (0+1) => hr)).prodMk_nhds tendsto_const_nhds

 /-- The exact radial projection decreases genuine ambient source distances. -/
 theorem radialMap_dist_le {p m : ℕ} (x y : Cartesian.Space p m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist (radialMap x) (radialMap y)≤
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : UniformSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toUniformSpace
  letI : Dist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toDist
  have ht := ((regularizedMap_tendsto x).mono_left nhdsWithin_le_nhds).dist
    ((regularizedMap_tendsto y).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  apply le_of_tendsto ht
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0 < ε from self_mem_nhdsWithin] with ε hε
  exact regularizedMap_dist_le hε x y

#print axioms regularizedMap_native_norm_bound
#print axioms regularizedMap_dist_le
#print axioms radialMap_dist_le

end
end RicciVerification.Blowdown
