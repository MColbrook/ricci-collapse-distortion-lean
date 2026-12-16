module

public import RicciVerification.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! Native differential-to-ambient-distance bridge for the actual source
Cartesian metrics. The tensor bound is explicit, and applications must
prove it for their actual Frechet derivative. Canonical manifold derivative
compatibility and the genuine Riemannian Lipschitz theorem are reused from
Mathlib/Tau Ceti contributors, Apache-2.0. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section

 theorem cartesianMap_native_bound {p m q n : ℕ}
    (F : Cartesian.Space p m → Cartesian.Space q n)
    (hTensor : ∀ x v,Cartesian.metricTensor (F x) (fderiv ℝ F x v) (fderiv ℝ F x v)≤
      Cartesian.metricTensor x v v) (x : Cartesian.Space p m) :
    letI := Cartesian.cartesianRiemannianBundle p m
    letI := Cartesian.cartesianRiemannianBundle q n
    ∀ u : TangentSpace 𝓘(ℝ,Cartesian.Space p m) x,
      ‖mfderiv 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Cartesian.Space q n) F x u‖≤‖u‖ := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Cartesian.cartesianRiemannianBundle q n
  intro u
  let v := NormedSpace.fromTangentSpace x u
  let L := mfderiv 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Cartesian.Space q n) F x
  have hcoords : NormedSpace.fromTangentSpace (F x) (L u)=fderiv ℝ F x v := by
    dsimp only [L,v]
    rw [mfderiv_eq_fderiv]
    rfl
  have hs : Cartesian.metricTensor x v v=‖u‖^2 := by
    change (Cartesian.riemannianMetric p m).inner x u u=‖u‖^2
    exact real_inner_self_eq_norm_sq u
  have ht : Cartesian.metricTensor (F x) (fderiv ℝ F x v) (fderiv ℝ F x v)=‖L u‖^2 := by
    rw [←hcoords]
    change (Cartesian.riemannianMetric q n).inner (F x) (L u) (L u)=‖L u‖^2
    exact real_inner_self_eq_norm_sq (L u)
  have hb := hTensor x v
  rw [hs,ht] at hb
  exact (sq_le_sq₀ (norm_nonneg (L u)) (norm_nonneg u)).mp hb

 theorem cartesianMap_dist_le {p m q n : ℕ}
    (F : Cartesian.Space p m → Cartesian.Space q n) (hF : ContDiff ℝ 1 F)
    (hTensor : ∀ x v,Cartesian.metricTensor (F x) (fderiv ℝ F x v) (fderiv ℝ F x v)≤
      Cartesian.metricTensor x v v) (x y : Cartesian.Space p m) :
    @dist (Cartesian.Space q n) (Cartesian.cartesianMetricSpace q n).toDist (F x) (F y)≤
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  letI := Cartesian.cartesianRiemannianBundle p m
  letI := Cartesian.cartesianRiemannianBundle q n
  letI : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
  letI : MetricSpace (Cartesian.Space q n) := Cartesian.cartesianMetricSpace q n
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : PseudoMetricSpace (Cartesian.Space q n) := (Cartesian.cartesianMetricSpace q n).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (Cartesian.Space q n) := (Cartesian.cartesianMetricSpace q n).toPseudoEMetricSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  letI : Dist (Cartesian.Space q n) := (Cartesian.cartesianMetricSpace q n).toDist
  letI : EDist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toEDist
  letI : EDist (Cartesian.Space q n) := (Cartesian.cartesianMetricSpace q n).toEDist
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space p m) (Cartesian.Space p m) :=
    Cartesian.cartesianMetricSpace_isRiemannian p m
  letI : IsRiemannianManifold 𝓘(ℝ,Cartesian.Space q n) (Cartesian.Space q n) :=
    Cartesian.cartesianMetricSpace_isRiemannian q n
  have hf : ContMDiff 𝓘(ℝ,Cartesian.Space p m) 𝓘(ℝ,Cartesian.Space q n) 1 F := hF.contMDiff
  have hLip : LipschitzWith 1 F := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (I := 𝓘(ℝ,Cartesian.Space p m)) (J := 𝓘(ℝ,Cartesian.Space q n)) hf one_ne_zero
    intro z u
    simpa only [NNReal.coe_one,one_mul] using cartesianMap_native_bound F hTensor z u
  simpa only [NNReal.coe_one,one_mul] using hLip.dist_le_mul x y

#print axioms cartesianMap_native_bound
#print axioms cartesianMap_dist_le

end
end RicciVerification.Geometry
