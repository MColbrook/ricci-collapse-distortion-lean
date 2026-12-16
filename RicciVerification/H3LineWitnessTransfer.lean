module

public import RicciVerification.H3PointDirectionLineCoordinates
public import RicciVerification.H3IncidenceLocalizedLineMass
import Mathlib.Tactic.FunProp

/-! Actual nearby-line witnesses and point/direction AE transfer.

Primary Codex AI authored these assemblies. Measurable null supersets turn an
arbitrary AE line predicate into a measurable exceptional set. The separately
credited actual nonzero-X line-parameter submersion pays its null pullback.
The conclusion is JOINT point/direction AE, written as AE point then AE direction;
it is not evaluated at an arbitrary fixed point or fixed speed.

The open product around a positive-speed reference follows from actual local
smoothness of the line-parameter map. No variable-speed transformation is
asserted to preserve measure. Almost every line's actual no-alternation is
obtained from the actual incidence BridgeGood theorem: select one genuine good
time, use the actual first pointed line and reanchor by a REAL translation,
then use Fubini to discard the second line. Relative line flags follow from
the proved one-dimensional phase agreement. Positive localized line mass
therefore yields an actual flagged phase witness inside the requested O.

All imported authorship remains as stated in the source files, including the
mathematical_review coordinate/submersion suppliers, source_inventory relative
phase/rectangle/uniformization suppliers, lean_reuse_review intersection supplier,
and primary localized measure assemblies. Canonical null supersets, AE selection,
product Fubini, topology and restrictions retain pinned Mathlib Apache 2.0
attribution, including Floris van Doorn, Johannes Hoelzl, Mario Carneiro,
Sebastien Gouezel, Jon Bannon and Jireh Loreaux, and original contributors.
No human review is claimed. This supplies CK v2 nearby-line components; it
asserts no ambient phase coverage, convexity, classification or NY estimate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3LineWitnessTransfer
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3PointDirectionLineCoordinates
  H3IncidencePhaseRectangles H3IncidencePhaseUniformization
  H3IncidenceRuledSurface H3TransverseIncidenceIntersection
  H3IncidenceLocalizedLineMass

/-- An arbitrary restricted-AE line predicate pulls back on the ACTUAL patch.
Its exceptional predicate need not have been assumed measurable. -/
theorem ae_point_ae_direction_of_ae_lines
    (B : Set LineData) (hB : MeasurableSet B) (P : LineData→Prop)
    (hP : ∀ᵐ l ∂((volume : Measure LineData).restrict B),P l) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      v.1≠0 → lineParameters p v∈B → P (lineParameters p v) := by
  have hglobal := (ae_restrict_iff' hB).mp hP
  obtain ⟨N,hsub,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hglobal)
  have havoid := ae_point_ae_direction_avoids_null N hNm hN0
  filter_upwards [havoid] with p hp
  filter_upwards [hp] with v hv
  intro hnonzero hb
  by_contra hn
  exact hv hnonzero (hsub (not_imp.mpr ⟨hb,hn⟩))

/-- One actual OPEN base/direction product lies over an open family of lines,
with positive X speed. Only local continuity on its nonzero patch is used. -/
theorem exists_open_positive_speed_product
    (B : Set LineData) (hBo : IsOpen B)
    (p0 : CoordinatePoint) (v0 : Horizontal) (hv0 : 0<v0.1)
    (hb : lineParameters p0 v0∈B) :
    ∃(U : Set CoordinatePoint)(V : Set Horizontal),
      IsOpen U ∧ IsOpen V ∧ p0∈U ∧ v0∈V ∧
        ∀p∈U,∀v∈V,0<v.1 ∧ lineParameters p v∈B := by
  have hc : ContinuousAt lineParameterMap (p0,v0) :=
    (contDiffAt_lineParameterMap (p0,v0) hv0.ne').continuousAt
  have hl : ∀ᶠ z : PointDirection in 𝓝 (p0,v0),lineParameterMap z∈B :=
    hc.eventually (hBo.mem_nhds hb)
  have hv : ∀ᶠ z : PointDirection in 𝓝 (p0,v0),0<z.2.1 :=
    (show ContinuousAt (fun z : PointDirection => z.2.1) (p0,v0) from by fun_prop).eventually
      (isOpen_Ioi.mem_nhds hv0)
  obtain ⟨W,hWsub,hWo,hw⟩ := mem_nhds_iff.mp (hv.and hl)
  obtain ⟨U,V,hU,hV,hp,hv',hprod⟩ := isOpen_prod_iff.mp hWo p0 v0 hw
  refine ⟨U,V,hU,hV,hp,hv',?_⟩
  intro p hp' v hv'
  have hh := hWsub (hprod (show (p,v)∈U×ˢV from ⟨hp',hv'⟩))
  change 0<v.1 ∧ lineParameterMap (p,v)∈B at hh
  exact hh

/-- AE actual outer lines have the original no-alternation property. This is
obtained from genuine pointed data, not by restricting joint AE to speed one. -/
theorem ae_outer_noAlternation_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∀ᵐ l : LineData ∂volume,RealAENoAlternation.AENoAlternation (outerCut E l) := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure LineData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Horizontal)
  have hpairs : ∀ᵐ pair : LineData×LineData ∂volume,
      RealAENoAlternation.AENoAlternation (outerCut E pair.1) := by
    filter_upwards [H3HorizontalIncidenceNullTransfer.ae_pair_time_BridgeGood E hE hpg]
      with pair hp
    obtain ⟨t,ht⟩ := hp.2.exists
    have hm := ht.2.1.1
    change RealAENoAlternation.AENoAlternation
      (H3CoordinateIdentification.lineCut E ((1 : ℝ),pair.1.1) (linePoint pair.1 t)) at hm
    rw [lineCut_linePoint] at hm
    exact aeNoAlternation_of_shift (outerCut E pair.1) t hm
  have hrows := Measure.ae_ae_of_ae_prod hpairs
  filter_upwards [hrows] with l hl
  obtain ⟨l2,hh⟩ := hl.exists
  exact hh

/-- Flags retain both actual membership and its matching relative phase. -/
theorem ae_linePhaseFlag_of_noAlternation
    (C : Set ℝ) (hC : MeasurableSet C) (hm : RealAENoAlternation.AENoAlternation C) :
    ∀ᵐ t : ℝ ∂volume,linePhaseFlag C t := by
  filter_upwards [RealAENoAlternation.ae_eq_phaseInterior C hC hm,
    RealAENoAlternation.ae_eq_phaseInterior Cᶜ hC.compl
      (RealAENoAlternation.aeNoAlternation_compl hm)] with t ht htc
  by_cases h : t∈C
  · exact Or.inl ⟨h,ht.mp h⟩
  · exact Or.inr ⟨h,htc.mp h⟩

/-- A positive localized mass contains a genuine line flag in that phase. -/
theorem ae_flagged_witness_of_positive_line_mass
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p)
    (B : Set LineData) (b : Bool) (O : Set CoordinatePoint)
    (hmass : ∀ᵐ l ∂((volume : Measure LineData).restrict B),
      0<(volume : Measure ℝ) {t : ℝ | linePoint l t∈phasePick E b∩O}) :
    ∀ᵐ l ∂((volume : Measure LineData).restrict B),
      ∃t : ℝ,linePoint l t∈phasePick E b∩O ∧ linePhaseFlag (outerCut E l) t := by
  filter_upwards [hmass,ae_restrict_of_ae (ae_outer_noAlternation_of_pointedGood E hE hpg)]
    with l hl hm
  have hflags := ae_linePhaseFlag_of_noAlternation (outerCut E l)
    (measurableSet_outerCut E hE l) hm
  obtain ⟨t,ht,hflag⟩ := exists_mem_of_measure_ne_zero_of_ae hl.ne' (ae_restrict_of_ae hflags)
  exact ⟨t,ht,hflag⟩

/-- Derived actual flagged witnesses with the correct AE point/direction scope. -/
theorem ae_point_ae_direction_flagged_witness
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p)
    (B : Set LineData) (hB : MeasurableSet B) (b : Bool) (O : Set CoordinatePoint)
    (hmass : ∀ᵐ l ∂((volume : Measure LineData).restrict B),
      0<(volume : Measure ℝ) {t : ℝ | linePoint l t∈phasePick E b∩O}) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      v.1≠0 → lineParameters p v∈B →
        ∃t : ℝ,linePoint (lineParameters p v) t∈phasePick E b∩O ∧
          linePhaseFlag (outerCut E (lineParameters p v)) t :=
  ae_point_ae_direction_of_ae_lines B hB _
    (ae_flagged_witness_of_positive_line_mass E hE hpg B b O hmass)

/-- The localized ACTUAL phase-family witness pays the mass premise above. -/
theorem flagged_local_witnesses_of_localized_phase_witness
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p)
    (q : RectangleCode) (A : Set PairData) (pair : PairData) (t lambda : ℝ)
    (hw : LocalizedPhaseWitness E q A pair t lambda)
    (O : Set CoordinatePoint) (hOo : IsOpen O) (hqO : phi pair t lambda∈O) :
    ∃B : Set LineData,IsOpen B ∧ transverseLine pair t lambda∈B ∧
      ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
        v.1≠0 → lineParameters p v∈B →
          ∃s : ℝ,linePoint (lineParameters p v) s∈phasePick E q.2.1∩O ∧
            linePhaseFlag (outerCut E (lineParameters p v)) s := by
  obtain ⟨B,hB,hb,hmass⟩ := hw.2.2.2.2.2 O hOo hqO
  exact ⟨B,hB,hb,ae_point_ae_direction_flagged_witness E hE hpg
    B hB.measurableSet q.2.1 O hmass⟩

end
end RicciVerification.H3LineWitnessTransfer

#print axioms RicciVerification.H3LineWitnessTransfer.ae_point_ae_direction_of_ae_lines
#print axioms RicciVerification.H3LineWitnessTransfer.exists_open_positive_speed_product
#print axioms RicciVerification.H3LineWitnessTransfer.ae_outer_noAlternation_of_pointedGood
#print axioms RicciVerification.H3LineWitnessTransfer.ae_linePhaseFlag_of_noAlternation
#print axioms RicciVerification.H3LineWitnessTransfer.ae_flagged_witness_of_positive_line_mass
#print axioms RicciVerification.H3LineWitnessTransfer.ae_point_ae_direction_flagged_witness
#print axioms RicciVerification.H3LineWitnessTransfer.flagged_local_witnesses_of_localized_phase_witness
