module

public import RicciVerification.H3TwoLegXChart
import Mathlib.Tactic.FunProp

/-! Retaining an EXACT two-leg endpoint while perturbing its base point.
Primary Codex AI authored these bodies, using the separately attributed
source_inventory complementary X chart and the earlier mathematical_review
Y-chart/group interfaces. The target and first-leg X mark remain fixed.
The actual rational inverse is continuous in the base coordinate whenever
the target X displacement is nonzero. Thus an actual open region of legs
containing a reference configuration still realizes the SAME target at
every sufficiently close base point. No fixed-start null pullback, open
parameter region, positive phase mass or phase coverage is assumed to
follow from this topology statement. Those analytic premises remain separate.
Canonical scalar/product continuity, open neighborhoods and continuous
preimages retain their pinned Mathlib original Apache 2.0 notices.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option Elab.async false
open Set Filter
open scoped Topology
namespace RicciVerification.H3TwoLegBasepointContinuity
noncomputable section
open H3TwoLeg

def endpointCoordinates (p : CoordinatePoint) (u : Legs) : CoordinatePoint :=
  pointCoordinates (endpoint (pointCoordinates.symm p) u.1 u.2)

def retarget (p : CoordinatePoint) (c : CoordinateMarkedEndpoint) : Legs :=
  H3TwoLegXChart.coordinateInverse (pointCoordinates.symm p) c

theorem retarget_formula (p : CoordinatePoint) (c : CoordinateMarkedEndpoint) :
    retarget p c=
      ((c.2,H3TwoLegXChart.coordinateRecoverSecond (pointCoordinates.symm p) c),
       (c.1.1.1-p.1.1-c.2,
        c.1.1.2-p.1.2-H3TwoLegXChart.coordinateRecoverSecond (pointCoordinates.symm p) c)) :=
  H3TwoLegXChart.coordinateInverse_formula (pointCoordinates.symm p) c

theorem continuous_base_numerator (c : CoordinateMarkedEndpoint) :
    Continuous (fun p : CoordinatePoint =>
      H3TwoLegXChart.coordinateNumerator (pointCoordinates.symm p) c) := by
  change Continuous (fun p : CoordinatePoint =>
    c.2*(c.1.1.2-p.1.2)-
      ((2*c.1.2-c.1.1.1*c.1.1.2)-(2*p.2-p.1.1*p.1.2)-
        (p.1.1*(c.1.1.2-p.1.2)-p.1.2*(c.1.1.1-p.1.1))))
  fun_prop

theorem continuousAt_retarget_base (p0 : CoordinatePoint) (c : CoordinateMarkedEndpoint)
    (hc : c.1.1.1-p0.1.1≠0) : ContinuousAt (fun p => retarget p c) p0 := by
  have hn := (continuous_base_numerator c).continuousAt (x:=p0)
  have hd : ContinuousAt (fun p : CoordinatePoint => c.1.1.1-p.1.1) p0 := by fun_prop
  have hb : ContinuousAt (fun p : CoordinatePoint =>
      H3TwoLegXChart.coordinateRecoverSecond (pointCoordinates.symm p) c) p0 := by
    exact hn.div hd hc
  have hx : ContinuousAt (fun p : CoordinatePoint => c.1.1.1-p.1.1-c.2) p0 := by fun_prop
  have hy : ContinuousAt (fun p : CoordinatePoint => c.1.1.2-p.1.2) p0 := by fun_prop
  simp_rw [retarget_formula]
  exact (continuousAt_const.prodMk hb).prodMk (hx.prodMk (hy.sub hb))

theorem retarget_mem_sourcePatch (p : CoordinatePoint) (c : CoordinateMarkedEndpoint)
    (hc : c.1.1.1-p.1.1≠0) : retarget p c∈H3TwoLegXChart.sourcePatch :=
  H3TwoLegXChart.coordinateInverse_mem (pointCoordinates.symm p) hc

theorem endpoint_retarget (p : CoordinatePoint) (c : CoordinateMarkedEndpoint)
    (hc : c.1.1.1-p.1.1≠0) : endpointCoordinates p (retarget p c)=c.1 := by
  have hh := congrArg Prod.fst
    (H3TwoLegXChart.coordinateAugmented_coordinateInverse (pointCoordinates.symm p) c hc)
  exact hh

theorem retarget_reference (p : CoordinatePoint) (u : Legs)
    (hu : u∈H3TwoLegXChart.sourcePatch) :
    retarget p (H3TwoLegXChart.coordinateAugmented (pointCoordinates.symm p) u)=u :=
  H3TwoLegXChart.coordinateInverse_coordinateAugmented (pointCoordinates.symm p) u hu

theorem reference_denominator (p : CoordinatePoint) (u : Legs) :
    (H3TwoLegXChart.coordinateAugmented (pointCoordinates.symm p) u).1.1.1-p.1.1=
      u.1.1+u.2.1 :=
  endpoint_x_sub (pointCoordinates.symm p) u.1 u.2

/-- A fixed reference endpoint is realized from every base in one actual open
neighborhood by legs in the given open region, retaining the nonzero-X patch. -/
theorem exists_open_basepoints_with_fixed_endpoint
    (p0 : CoordinatePoint) (B : Set Legs) (hBo : IsOpen B)
    (u0 : Legs) (huB : u0∈B) (huX : u0∈H3TwoLegXChart.sourcePatch) :
    ∃U : Set CoordinatePoint,IsOpen U ∧ p0∈U ∧
      ∀p∈U,∃u : Legs,u∈B ∧ u∈H3TwoLegXChart.sourcePatch ∧
        endpointCoordinates p u=endpointCoordinates p0 u0 := by
  let c := H3TwoLegXChart.coordinateAugmented (pointCoordinates.symm p0) u0
  have hd0 : c.1.1.1-p0.1.1≠0 := by
    rw [reference_denominator]
    exact huX
  have href : retarget p0 c=u0 := retarget_reference p0 u0 huX
  have hrB : retarget p0 c∈B := by rw [href];exact huB
  have hBnear : ∀ᶠ p in 𝓝 p0,retarget p c∈B :=
    (continuousAt_retarget_base p0 c hd0).eventually (hBo.mem_nhds hrB)
  have hdcont : ContinuousAt (fun p : CoordinatePoint => c.1.1.1-p.1.1) p0 := by fun_prop
  have hdnear : ∀ᶠ p in 𝓝 p0,c.1.1.1-p.1.1≠0 :=
    hdcont.eventually ((isOpen_ne (x:=(0 : ℝ))).mem_nhds hd0)
  obtain ⟨U,hUsub,hUo,hpU⟩ := mem_nhds_iff.mp (hBnear.and hdnear)
  refine ⟨U,hUo,hpU,?_⟩
  intro p hp
  obtain ⟨hb,hd⟩ := hUsub hp
  refine ⟨retarget p c,hb,retarget_mem_sourcePatch p c hd,?_⟩
  exact endpoint_retarget p c hd

end
end RicciVerification.H3TwoLegBasepointContinuity

#print axioms RicciVerification.H3TwoLegBasepointContinuity.endpointCoordinates
#print axioms RicciVerification.H3TwoLegBasepointContinuity.retarget
#print axioms RicciVerification.H3TwoLegBasepointContinuity.retarget_formula
#print axioms RicciVerification.H3TwoLegBasepointContinuity.continuous_base_numerator
#print axioms RicciVerification.H3TwoLegBasepointContinuity.continuousAt_retarget_base
#print axioms RicciVerification.H3TwoLegBasepointContinuity.retarget_mem_sourcePatch
#print axioms RicciVerification.H3TwoLegBasepointContinuity.endpoint_retarget
#print axioms RicciVerification.H3TwoLegBasepointContinuity.retarget_reference
#print axioms RicciVerification.H3TwoLegBasepointContinuity.reference_denominator
#print axioms RicciVerification.H3TwoLegBasepointContinuity.exists_open_basepoints_with_fixed_endpoint
