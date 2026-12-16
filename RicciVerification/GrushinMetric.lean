module

public import RicciVerification.MetricPathPresentation
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The genuine positive Grushin metric du²+u⁻²dZ² and its actual
metric completion, exactly as defined in source Proposition 6.1.
The canonical warped-product/restriction constructors and metric completion
are reused from Mathlib/Tau Ceti (Apache-2.0). No Grushin embedding theorem,
distance comparison or limit theorem is assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000
namespace RicciVerification.Grushin
noncomputable section

abbrev positiveRadii : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0,isOpen_Ioi⟩
abbrev PositiveSpace := positiveRadii × ℝ
abbrev model := 𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)

abbrev realMetric := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top

def baseMetric : ContMDiffRiemannianMetric 𝓘(ℝ,ℝ) ∞ ℝ
    (fun r : positiveRadii => TangentSpace 𝓘(ℝ,ℝ) r) :=
  realMetric.restrictOpenTangentSpace positiveRadii

def warp (r : positiveRadii) : ℝ := (r : ℝ)⁻¹

theorem warp_contMDiff : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ warp :=
  (contMDiff_subtypeVal (n := ∞)).inv₀ (fun r => r.property.ne')

theorem warp_pos (r : positiveRadii) : 0 < warp r := inv_pos.mpr r.property

def riemannianMetric : ContMDiffRiemannianMetric model ∞ (ℝ × ℝ)
    (fun q : PositiveSpace => TangentSpace model q) :=
  baseMetric.warpedProdTangentSpace warp warp_contMDiff (fun r => (warp_pos r).ne') realMetric

theorem riemannianMetric_inner (q : PositiveSpace) (u v : TangentSpace model q) :
    riemannianMetric.inner q u v = u.1*v.1+(q.1 : ℝ)⁻¹^2*(u.2*v.2) := by
  rw [riemannianMetric,ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    tangentSpaceProdEquiv_apply,baseMetric,ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner]
  simp only [realMetric,ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.riemannianMetricVectorSpace_inner,Real.inner_apply,warp,
    NormedSpace.fromTangentSpace,tangentSpaceOpenEquiv_apply,tangentSpaceProdEquiv_apply,
    tangentSpaceCastModel,ContinuousLinearEquiv.coe_mk,LinearEquiv.coe_mk]
  rfl

/-- The actual smooth inclusion in the source coordinate plane. -/
def inclusion (q : PositiveSpace) : ℝ × ℝ := (q.1,q.2)

theorem inclusion_contMDiff : ContMDiff model 𝓘(ℝ,ℝ × ℝ) ∞ inclusion :=
  (contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space contMDiff_snd

/-- Adapted from the project's native positive-base coordinate derivative,
WarpedMetric.warpedBaseAmbient_mvfderiv; no metric statement is imported. -/
theorem inclusion_mvfderiv (q : PositiveSpace) (v : TangentSpace model q) :
    mvfderiv model inclusion q v = v := by
  have hr : MDifferentiableAt model 𝓘(ℝ,ℝ) (fun q : PositiveSpace => (q.1 : ℝ)) q :=
    (contMDiff_subtypeVal.comp contMDiff_fst (n := 1)).mdifferentiableAt one_ne_zero
  have hz : MDifferentiableAt model 𝓘(ℝ,ℝ) (fun q : PositiveSpace => q.2) q := mdifferentiableAt_snd
  change mvfderiv model (fun q : PositiveSpace => ((q.1 : ℝ),q.2)) q v = _
  rw [hr.mvfderiv_prodMk_apply hz]
  apply Prod.ext
  · change mvfderiv model (Subtype.val ∘ Prod.fst) q v = v.1
    rw [mvfderiv_comp_apply q (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
      mdifferentiableAt_fst,mfderiv_fst]
    exact mvfderiv_subtype_val_apply q.1 v.1
  · change mfderiv model 𝓘(ℝ,ℝ) Prod.snd q v = v.2
    rw [mfderiv_snd]
    rfl

instance positiveRadii_connected : ConnectedSpace positiveRadii := by
  change ConnectedSpace (Set.Ioi (0 : ℝ))
  exact isConnected_iff_connectedSpace.mp ⟨⟨1,by norm_num⟩,isPreconnected_Ioi⟩

@[instance_reducible] def positiveMetricSpace : MetricSpace PositiveSpace :=
  Geometry.pathMetric riemannianMetric

theorem positiveMetricSpace_topology : positiveMetricSpace.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace PositiveSpace) := rfl

theorem positiveMetricSpace_isRiemannian :
    letI : RiemannianBundle (fun q : PositiveSpace => TangentSpace model q) := ⟨riemannianMetric.toRiemannianMetric⟩
    letI : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
    IsRiemannianManifold model PositiveSpace := Geometry.pathMetric_isRiemannian riemannianMetric

section Completion
local instance : MetricSpace PositiveSpace := positiveMetricSpace
local instance : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

/-- The metric completion required by the original paper's definition. -/
abbrev HalfPlane := UniformSpace.Completion PositiveSpace

noncomputable instance halfPlaneMetric : MetricSpace HalfPlane := inferInstance
instance halfPlaneComplete : CompleteSpace HalfPlane := inferInstance

def toHalfPlane (q : PositiveSpace) : HalfPlane := q

theorem toHalfPlane_dist (q q' : PositiveSpace) :
    dist (toHalfPlane q) (toHalfPlane q') = @dist PositiveSpace positiveMetricSpace.toDist q q' :=
  UniformSpace.Completion.coe_isometry.dist_eq q q'

theorem denseRange_toHalfPlane : DenseRange toHalfPlane := UniformSpace.Completion.denseRange_coe

end Completion
end
end RicciVerification.Grushin
