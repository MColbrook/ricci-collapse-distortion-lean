module

public import RicciVerification.BlowdownCompletedProjection
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Actual spherical-fibre distances in the source metric. The angular
map uses the canonical round sphere and the genuine polar differential.
The canonical round Riemannian distance (not the chord distance) gives
an ambient source distance bound of pi times the exact paper warp f.
Canonical sphere-distance and derivative-to-distance proofs are reused
from pinned Tau Ceti, Apache-2.0. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold InnerProductGeometry
open scoped ContDiff ENNReal NNReal Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

local instance sphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

/-- The actual fixed positive radius and fixed group angular inclusion. -/
def angularParameter {p m : ℕ} (a : Cartesian.WarpedBase m) (x : Cartesian.RoundSphere p) :
    Cartesian.WarpedPolarDomain p m := (a,x)

 theorem angularParameter_contMDiff {p m : ℕ} (a : Cartesian.WarpedBase m) :
    ContMDiff (𝓡 p) (Cartesian.warpedPolarModel p m) ∞ (@angularParameter p m a) :=
    contMDiff_const.prodMk contMDiff_id

 theorem angularParameter_mfderiv {p m : ℕ} (a : Cartesian.WarpedBase m)
    (x : Cartesian.RoundSphere p) (v : TangentSpace (𝓡 p) x) :
    mfderiv (𝓡 p) (Cartesian.warpedPolarModel p m) (angularParameter a) x v=(0,v) := by
  have h := (mdifferentiableAt_const (I := 𝓡 p) (I' := Cartesian.warpedBaseModel m)
    (c := a) (x := x)).mfderiv_prodMk_apply mdifferentiableAt_id v
  convert! h using 1 <;> simp [mfderiv_const,mfderiv_id] <;> rfl

 def angularMap {p m : ℕ} (a : Cartesian.WarpedBase m) (x : Cartesian.RoundSphere p) :
    Cartesian.Space p m := Cartesian.warpedPolarAmbientMap (angularParameter a x)

 theorem angularMap_contMDiff {p m : ℕ} (a : Cartesian.WarpedBase m) :
    ContMDiff (𝓡 p) 𝓘(ℝ,Cartesian.Space p m) ∞ (@angularMap p m a) :=
    (Cartesian.warpedPolarAmbientMap_contMDiff p m).comp (angularParameter_contMDiff a)

 theorem angularMap_mfderiv {p m : ℕ} (a : Cartesian.WarpedBase m)
    (x : Cartesian.RoundSphere p) (v : TangentSpace (𝓡 p) x) :
    mfderiv (𝓡 p) 𝓘(ℝ,Cartesian.Space p m) (angularMap a) x v=
      mfderiv (Cartesian.warpedPolarModel p m) 𝓘(ℝ,Cartesian.Space p m)
        Cartesian.warpedPolarAmbientMap (a,x) (0,v) := by
  have h := mfderiv_comp_apply x
    ((Cartesian.warpedPolarAmbientMap_contMDiff p m).mdifferentiableAt
      (x := angularParameter a x) (by simp))
    ((angularParameter_contMDiff a).mdifferentiableAt (x := x) (by simp)) v
  rw [angularParameter_mfderiv] at h
  exact h

 theorem angularMap_metric {p m : ℕ} (a : Cartesian.WarpedBase m)
    (x : Cartesian.RoundSphere p) (v w : TangentSpace (𝓡 p) x) :
    (Cartesian.riemannianMetric p m).inner (angularMap a x)
      (mfderiv (𝓡 p) 𝓘(ℝ,Cartesian.Space p m) (angularMap a) x v)
      (mfderiv (𝓡 p) 𝓘(ℝ,Cartesian.Space p m) (angularMap a) x w)=
      (paperF (a.1 : ℝ))^2*Cartesian.roundBilinearForm x v w := by
  rw [angularMap_mfderiv,angularMap_mfderiv,Cartesian.riemannianMetric_inner]
  change Cartesian.metricTensor (Cartesian.warpedPolarAmbientMap (a,x))
    (mvfderiv (Cartesian.warpedPolarModel p m) Cartesian.warpedPolarAmbientMap (a,x) (0,v))
    (mvfderiv (Cartesian.warpedPolarModel p m) Cartesian.warpedPolarAmbientMap (a,x) (0,w))=_
  rw [Cartesian.warpedPolarAmbientMap_metric_pairing,Cartesian.warpedRiemannianMetric_inner]
  simp

 theorem roundBilinearForm_self {p : ℕ} (x : Cartesian.RoundSphere p)
    (v : TangentSpace (𝓡 p) x) : Cartesian.roundBilinearForm x v v=‖v‖^2 := by
  change inner ℝ (mvfderiv (𝓡 p) (Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) x v)
    (mvfderiv (𝓡 p) (Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) x v)=‖v‖^2
  rw [←TauCeti.inner_tangentSpace_sphere]
  exact real_inner_self_eq_norm_sq v

/-- Canonical round angular distance bounds the actual ambient source distance. -/
 theorem sphereMap_distance_le_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E=n+1)] (hn : n ≠ 0)
    {p m : ℕ} {C : ℝ} (hC : 0 < C) (f : Metric.sphere (0 : E) 1 → Cartesian.Space p m)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,Cartesian.Space p m) 1 f)
    (hmetric : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      (Cartesian.riemannianMetric p m).inner (f x)
        (mfderiv (𝓡 n) 𝓘(ℝ,Cartesian.Space p m) f x v)
        (mfderiv (𝓡 n) 𝓘(ℝ,Cartesian.Space p m) f x v)≤C ^ 2*‖v‖^2)
    (x y : Metric.sphere (0 : E) 1) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist (f x) (f y)≤
      C*angle (x : E) (y : E) := by
  letI := Cartesian.cartesianRiemannianBundle p m
  let Cnn : ℝ≥0 := ⟨C,hC.le⟩
  have hCn0 : Cnn ≠ 0 := by
    intro h
    have hc := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact hC.ne' hc
  have hnorm : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      ‖mfderiv (𝓡 n) 𝓘(ℝ,Cartesian.Space p m) f x v‖≤Cnn*‖v‖ := by
    intro x v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [(Cartesian.riemannianMetric p m).norm_sq,mul_pow]
    exact hmetric x v
  have hdist := TauCeti.Manifold.riemannianEDist_le_mul hf hCn0 hnorm x y
  rw [TauCeti.riemannianEDist_sphere hn] at hdist
  have hcast : (Cnn : ℝ≥0∞)=ENNReal.ofReal C := by
    rw [←ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hcast,←ENNReal.ofReal_mul hC.le] at hdist
  have he : @edist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toEDist (f x) (f y)≤
      ENNReal.ofReal (C*angle (x : E) (y : E)) := by
    rw [Cartesian.cartesianMetricSpace_edist_eq]
    exact hdist
  rw [@edist_dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (angle_nonneg _ _))).mp he

 theorem angularMap_distance_le_angle {p m : ℕ} (hp : p ≠ 0)
    (a : Cartesian.WarpedBase m) (x y : Cartesian.RoundSphere p) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (angularMap a x) (angularMap a y)≤
        paperF (a.1 : ℝ)*angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) := by
  apply sphereMap_distance_le_angle hp (paperF_pos a.1.property) (angularMap a)
    ((angularMap_contMDiff a).of_le (by simp))
  intro x v
  rw [angularMap_metric,roundBilinearForm_self]

 theorem angularMap_distance_le {p m : ℕ} (hp : p ≠ 0)
    (a : Cartesian.WarpedBase m) (x y : Cartesian.RoundSphere p) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (angularMap a x) (angularMap a y)≤Real.pi*paperF (a.1 : ℝ) := by
  apply (angularMap_distance_le_angle hp a x y).trans
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (angle_le_pi (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p))
      (paperF_pos a.1.property).le

 theorem paperF_strictMono : StrictMono paperF := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(paperF_hasDerivAt r).deriv]
  exact mul_pos (Real.rpow_pos_of_pos (paperU_pos r) _)
    (by have h := paperV_lt_one r;linarith)

#print axioms angularMap_metric
#print axioms sphereMap_distance_le_angle
#print axioms angularMap_distance_le_angle
#print axioms angularMap_distance_le
#print axioms paperF_strictMono

end
end RicciVerification.Blowdown