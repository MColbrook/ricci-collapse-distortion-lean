module

public import RicciVerification.GrushinMetric
public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-! Genuine distance estimates in the positive Grushin metric. The radial
coordinate is one-Lipschitz; constant-height lines and constant-central
radial rays give the actual three-segment path bound. These are intrinsic
Riemannian distances, not an independently defined comparison metric.
The canonical derivative-to-distance and convex restriction theorems are
reused from Mathlib/Tau Ceti, Apache-2.0. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin
noncomputable section

/-- The actual first coordinate in the source half-plane. -/
def radial (q : PositiveSpace) : ℝ := q.1

theorem radial_contMDiff : ContMDiff model 𝓘(ℝ,ℝ) ∞ radial :=
  contMDiff_subtypeVal.comp contMDiff_fst

theorem radial_mvfderiv (q : PositiveSpace) (v : TangentSpace model q) :
    mvfderiv model radial q v = v.1 := by
  change mvfderiv model (Subtype.val ∘ Prod.fst) q v = v.1
  rw [mvfderiv_comp_apply q (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
    mdifferentiableAt_fst,mfderiv_fst]
  exact mvfderiv_subtype_val_apply q.1 v.1

/-- A genuine radial ray, parametrized by its positive radius. -/
def radialRay (z : ℝ) (r : positiveRadii) : PositiveSpace := (r,z)

theorem radialRay_contMDiff (z : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) model ∞ (radialRay z) := contMDiff_id.prodMk contMDiff_const

theorem radialRay_mfderiv (z : ℝ) (r : positiveRadii)
    (v : TangentSpace 𝓘(ℝ,ℝ) r) :
    mfderiv 𝓘(ℝ,ℝ) model (radialRay z) r v = (v,0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : positiveRadii => s) r := mdifferentiableAt_id
  have h2 : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun _ : positiveRadii => z) r := mdifferentiableAt_const
  unfold radialRay model
  rw [h1.mfderiv_prodMk_apply h2 v]
  rw [show (fun s : positiveRadii => s) = id from rfl,mfderiv_id,mfderiv_const]
  rfl

/-- A genuine constant-radius vertical line. -/
def verticalLine (r : positiveRadii) (z : ℝ) : PositiveSpace := (r,z)

theorem verticalLine_contMDiff (r : positiveRadii) :
    ContMDiff 𝓘(ℝ,ℝ) model ∞ (verticalLine r) := contMDiff_const.prodMk contMDiff_id

theorem verticalLine_mfderiv (r : positiveRadii) (z : ℝ)
    (v : TangentSpace 𝓘(ℝ,ℝ) z) :
    mfderiv 𝓘(ℝ,ℝ) model (verticalLine r) z v = (0,v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun _ : ℝ => r) z := mdifferentiableAt_const
  have h2 : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => t) z := mdifferentiableAt_id
  unfold verticalLine model
  rw [h1.mfderiv_prodMk_apply h2 v]
  rw [show (fun t : ℝ => t) = id from rfl,mfderiv_id,mfderiv_const]
  rfl

section ActualMetric
local instance : RiemannianBundle (fun q : PositiveSpace => TangentSpace model q) :=
  ⟨riemannianMetric.toRiemannianMetric⟩
local instance : MetricSpace PositiveSpace := positiveMetricSpace
local instance : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance : IsRiemannianManifold model PositiveSpace := positiveMetricSpace_isRiemannian

/-- The source radial coordinate is one-Lipschitz for the actual path metric. -/
theorem radial_lipschitz : LipschitzWith 1 radial := by
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    (radial_contMDiff.of_le (by simp)) one_ne_zero
  intro q v
  simp only [NNReal.coe_one,one_mul]
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv model radial q v‖ ≤ ‖v‖
  rw [radial_mvfderiv]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Real.norm_eq_abs,sq_abs,riemannianMetric.norm_sq,riemannianMetric_inner]
  nlinarith [mul_nonneg (sq_nonneg ((q.1 : ℝ)⁻¹)) (mul_self_nonneg v.2)]

/-- Radial displacement is bounded by the actual intrinsic distance. -/
theorem radial_dist_le (q q' : PositiveSpace) :
    |(q.1 : ℝ)-(q'.1 : ℝ)| ≤ @dist PositiveSpace positiveMetricSpace.toDist q q' := by
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq,radial] using
    radial_lipschitz.dist_le_mul q q'

/-- Each constant-central ray has its genuine Euclidean radial distance. -/
theorem radialRay_lipschitz (z : ℝ) : LipschitzWith 1 (radialRay z) := by
  letI : RiemannianBundle (fun r : positiveRadii => TangentSpace 𝓘(ℝ,ℝ) r) :=
    TauCeti.Manifold.instRiemannianBundleOpen positiveRadii
  letI : IsRiemannianManifold 𝓘(ℝ,ℝ) positiveRadii :=
    positiveRadii.isRiemannianManifold_of_convex (convex_Ioi (0 : ℝ))
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((radialRay_contMDiff z).of_le (by simp)) one_ne_zero
  intro r v
  simp only [NNReal.coe_one,one_mul]
  change ‖mfderiv 𝓘(ℝ,ℝ) model (radialRay z) r v‖ ≤ ‖v‖
  rw [radialRay_mfderiv]
  rw [TauCeti.Manifold.norm_tangentSpace_open positiveRadii r v,norm_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace_apply,tangentSpaceOpenEquiv_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [riemannianMetric.norm_sq,riemannianMetric_inner]
  simp [Real.norm_eq_abs,sq_abs,pow_two]

theorem radialRay_dist (z : ℝ) (r s : positiveRadii) :
    @dist PositiveSpace positiveMetricSpace.toDist (r,z) (s,z) = |(r : ℝ)-(s : ℝ)| := by
  apply le_antisymm
  · simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq,radialRay] using
      (radialRay_lipschitz z).dist_le_mul r s
  · exact radial_dist_le (r,z) (s,z)

/-- The source vertical speed at height r is exactly r inverse. -/
theorem verticalLine_lipschitz (r : positiveRadii) :
    LipschitzWith (NNReal.mk (r : ℝ)⁻¹ (inv_pos.mpr r.property).le) (verticalLine r) := by
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((verticalLine_contMDiff r).of_le (by simp)) (by
      rw [← NNReal.coe_ne_zero]
      simpa only [NNReal.coe_mk] using inv_ne_zero r.property.ne')
  intro z v
  change ‖mfderiv 𝓘(ℝ,ℝ) model (verticalLine r) z v‖ ≤ (r : ℝ)⁻¹ * ‖v‖
  rw [verticalLine_mfderiv]
  rw [norm_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr r.property.le) (norm_nonneg _))).mp
  rw [riemannianMetric.norm_sq,riemannianMetric_inner]
  simp only [verticalLine,Real.norm_eq_abs,mul_pow,sq_abs,zero_mul,zero_add]
  exact le_of_eq (by ring)

theorem verticalLine_dist_le (r : positiveRadii) (z w : ℝ) :
    @dist PositiveSpace positiveMetricSpace.toDist (r,z) (r,w) ≤ |z-w|/(r : ℝ) := by
  simpa only [verticalLine,NNReal.coe_mk,Real.dist_eq,div_eq_mul_inv,mul_comm] using
    (verticalLine_lipschitz r).dist_le_mul z w

/-- The actual three-segment path estimate used at the Grushin boundary. -/
theorem three_segment_distance_le (q q' : PositiveSpace) (h : positiveRadii) :
    @dist PositiveSpace positiveMetricSpace.toDist q q' ≤
      |(q.1 : ℝ)-(h : ℝ)|+|(q'.1 : ℝ)-(h : ℝ)|+|q.2-q'.2|/(h : ℝ) := by
  have h1 := dist_triangle q (h,q.2) (h,q'.2)
  have h2 := dist_triangle q (h,q'.2) q'
  have hv := verticalLine_dist_le h q.2 q'.2
  rw [radialRay_dist q.2 q.1 h] at h1
  have hr : dist (h,q'.2) q' = |(q'.1 : ℝ)-(h : ℝ)| := by
    change dist (h,q'.2) (q'.1,q'.2) = _
    rw [radialRay_dist,abs_sub_comm]
  rw [hr] at h2
  linarith

end ActualMetric
end
end RicciVerification.Grushin
