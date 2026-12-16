module

public import RicciVerification.H3TwoLegBasepointContinuity
public import RicciVerification.H3TwoLegPhasePropagation
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Restrict

/-! Supported AE starts produce an actual ambient essential endpoint phase.
Primary Codex AI authored this assembly of the actual fixed-target inverse,
measure-support positive neighborhoods, canonical positive-measure/AE point
selection and the existing actual X-patch null-image propagation theorem.
The last supplier retains its separately recorded mathematical_review draft
and primary elaboration provenance; the complementary X inverse retains
source_inventory authorship. Support is not essential-interior membership.
The open leg region and displayed AE endpoint-error hypothesis remain
inputs; constructing them from line witnesses is a separate obligation.
This lemma neither assumes ambient phase coverage nor claims CK5.8 or NY.
Canonical support/restriction/AE selection and topology retain the pinned
Mathlib original Apache 2.0 notices, including Jon Bannon, Jireh Loreaux,
Johannes Hoelzl, Mario Carneiro and the original contributors.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3SupportedEndpointPhase
noncomputable section
open H3TwoLeg H3TwoLegBasepointContinuity EssentialPhase

/-- Choose an actual phase-correct start inside the open retargeting region,
then retain the EXACT reference endpoint. No fixed exceptional start is used. -/
theorem phaseInterior_endpoint_of_supported_ae_starts
    (E : Set CoordinatePoint) (p0 : CoordinatePoint)
    (hp : p0∈phaseSupport (volume : Measure CoordinatePoint) E)
    (U0 : Set CoordinatePoint) (hU0o : IsOpen U0) (hpU0 : p0∈U0)
    (B : Set Legs) (hBo : IsOpen B) (u0 : Legs)
    (huB : u0∈B) (huX : u0∈H3TwoLegXChart.sourcePatch)
    (herror : ∀ᵐ x : CoordinatePoint ∂volume,x∈U0 → x∈E →
      (volume : Measure Legs) (B\{u : Legs | endpointCoordinates x u∈E})=0) :
    endpointCoordinates p0 u0∈phaseInterior (volume : Measure CoordinatePoint) E := by
  obtain ⟨U1,hU1o,hpU1,hrealize⟩ :=
    exists_open_basepoints_with_fixed_endpoint p0 B hBo u0 huB huX
  let W : Set CoordinatePoint := U0∩U1
  have hWo : IsOpen W := hU0o.inter hU1o
  have hpW : p0∈W := ⟨hpU0,hpU1⟩
  have hsupport : p0∈((volume : Measure CoordinatePoint).restrict E).support := hp
  have hpos : 0<(volume : Measure CoordinatePoint) (W∩E) := by
    have hh := (Measure.mem_support_iff_forall
      (μ:=((volume : Measure CoordinatePoint).restrict E)) p0).mp hsupport W (hWo.mem_nhds hpW)
    simpa only [Measure.restrict_apply hWo.measurableSet] using hh
  obtain ⟨x,hx,hxGood⟩ := exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae herror)
  obtain ⟨⟨hxU0,hxU1⟩,hxE⟩ := hx
  obtain ⟨u,huB',huX',huEndpoint⟩ := hrealize x hxU1
  have hxError : (volume : Measure Legs) (B\{u : Legs | endpointCoordinates x u∈E})=0 :=
    hxGood hxU0 hxE
  have hxPhase : endpointCoordinates x u∈phaseInterior (volume : Measure CoordinatePoint) E :=
    H3TwoLegPhasePropagation.endpoint_mem_phaseInterior_xPatch
      (pointCoordinates.symm x) B hBo E hxError u huB' huX'
  rw [huEndpoint] at hxPhase
  exact hxPhase

end
end RicciVerification.H3SupportedEndpointPhase

#print axioms RicciVerification.H3SupportedEndpointPhase.phaseInterior_endpoint_of_supported_ae_starts
