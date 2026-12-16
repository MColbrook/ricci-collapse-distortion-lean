module

public import RicciVerification.H3LineWitnessTransfer
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

/-! Actual two-leg mass suppliers from AE nearby-line mass.

Primary Codex AI authored this module. The actual line map and restricted-AE
pullback are the separately attributed H3LineWitnessTransfer suppliers. The
second leg is based at the ACTUAL first endpoint. A measurable Fubini swap,
fixed-direction actual flow measure preservation, then a measurable AE-fiber
swap pay this moving basepoint. No arbitrary fixed-base AE assertion occurs.

The actual line-section mass is Borel by canonical measurable section mass;
the global rational line-parameter map is only asserted Borel across zero X
speed. The actual mass-condition implication is consequently measurable.
Both legs inherit its AE conclusion on their nonzero-X patches. The final
localized supplier uses the actual selected-phase surface family, not an
assumed mass condition. Exceptions may depend on the prescribed spatial O.

Imported authors and original canonical reuse retain their notices. Canonical
product/AE-fiber/Fubini and measurable section-mass APIs retain Floris van
Doorn, Johannes Hoelzl, Mario Carneiro and original Mathlib Apache 2.0 credits;
actual fixed-time right-flow MP retains its earlier owned derivation. This
is an AI-authored source; independent AI source reviews and native acceptance
are separate records. No phase coverage, convexity, classification or NY
conclusion is asserted here.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace RicciVerification.H3TwoLegLineMassTransfer
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3PointDirectionLineCoordinates
  H3IncidenceFamilySubmersion H3IncidencePhaseRectangles
  H3IncidencePhaseUniformization H3IncidenceRuledSurface
  H3TransverseIncidenceIntersection H3IncidenceLocalizedLineMass H3LineWitnessTransfer

/-- Measurable point/direction AE predicates also hold on the actual second
leg, with its moving midpoint. The fixed first direction is used before Fubini. -/
theorem ae_second_leg_of_ae_point_direction
    (P : CoordinatePoint→Horizontal→Prop)
    (hPm : MeasurableSet {q : PointDirection | P q.1 q.2})
    (hP : ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,P p v) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,P (H3CoordinateIdentification.rightFlow v 1 p) w := by
  have hswap : ∀ᵐ w : Horizontal ∂volume,∀ᵐ p : CoordinatePoint ∂volume,P p w :=
    (Measure.ae_ae_comm hPm).mp hP
  have hfixed (v : Horizontal) :
      ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ w : Horizontal ∂volume,
        P (H3CoordinateIdentification.rightFlow v 1 p) w := by
    have hw : ∀ᵐ w : Horizontal ∂volume,∀ᵐ p : CoordinatePoint ∂volume,
        P (H3CoordinateIdentification.rightFlow v 1 p) w :=
      hswap.mono (fun w hw => EssentialPhaseTransport.ae_comp_of_measurePreserving
        (H3HorizontalIncidenceNullTransfer.oldRightFlow_measurePreserving v 1) hw)
    have hc : Continuous (fun q : PointDirection =>
        (H3CoordinateIdentification.rightFlow v 1 q.1,q.2)) := by
      have hi : Continuous (fun q : PointDirection => ((v,(1 : ℝ)),q.1)) := by fun_prop
      exact (H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.comp hi).prodMk
        continuous_snd
    have hS : MeasurableSet {q : PointDirection |
        P (H3CoordinateIdentification.rightFlow v 1 q.1) q.2} :=
      hPm.preimage hc.measurable
    exact (Measure.ae_ae_comm hS).mpr hw
  have hV : ∀ᵐ v : Horizontal ∂volume,∀ᵐ p : CoordinatePoint ∂volume,
      ∀ᵐ w : Horizontal ∂volume,P (H3CoordinateIdentification.rightFlow v 1 p) w :=
    Filter.Eventually.of_forall hfixed
  have hc : Continuous (fun q : (Horizontal×CoordinatePoint)×Horizontal =>
      (H3CoordinateIdentification.rightFlow q.1.1 1 q.1.2,q.2)) := by
    have hi : Continuous (fun q : (Horizontal×CoordinatePoint)×Horizontal =>
        ((q.1.1,(1 : ℝ)),q.1.2)) := by fun_prop
    exact (H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.comp hi).prodMk
      continuous_snd
  have hFiber : MeasurableSet {q : Horizontal×CoordinatePoint |
      ∀ᵐ w : Horizontal ∂volume,P (H3CoordinateIdentification.rightFlow q.1 1 q.2) w} :=
    HeisenbergPointedLineGoodFlags.measurableSet_ae_fibers
      (volume : Measure Horizontal) _ (hPm.preimage hc.measurable)
  exact (Measure.ae_ae_comm hFiber).mp hV

/-- BOTH actual leg predicates in one nested-AE configuration statement. -/
theorem ae_both_legs_of_ae_point_direction
    (P : CoordinatePoint→Horizontal→Prop)
    (hPm : MeasurableSet {q : PointDirection | P q.1 q.2})
    (hP : ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,P p v) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,
        P p v ∧ P (H3CoordinateIdentification.rightFlow v 1 p) w := by
  filter_upwards [hP,ae_second_leg_of_ae_point_direction P hPm hP] with p hp hs
  filter_upwards [hp,hs] with v hv hs
  filter_upwards [hs] with w hw
  exact ⟨hv,hw⟩

/-- Literal one-dimensional mass of an actual global line section. -/
def lineMass (F : Set CoordinatePoint) (l : LineData) : ℝ≥0∞ :=
  (volume : Measure ℝ) {t : ℝ | linePoint l t∈F}

theorem measurable_lineMass (F : Set CoordinatePoint) (hF : MeasurableSet F) :
    Measurable (lineMass F) := by
  have hs : MeasurableSet {q : LineData×ℝ | linePoint q.1 q.2∈F} :=
    hF.preimage contDiff_lineEvaluation.continuous.measurable
  exact measurable_measure_prodMk_left hs

theorem measurable_lineParameterMap : Measurable lineParameterMap := by
  unfold lineParameterMap lineParameters
  fun_prop

/-- The actual conditional mass input, only on the nonzero-X line patch. -/
def LineMassCondition (B : Set LineData) (F : Set CoordinatePoint)
    (p : CoordinatePoint) (v : Horizontal) : Prop :=
  v.1≠0 → lineParameters p v∈B → 0<lineMass F (lineParameters p v)

theorem measurableSet_LineMassCondition
    (B : Set LineData) (hB : MeasurableSet B)
    (F : Set CoordinatePoint) (hF : MeasurableSet F) :
    MeasurableSet {q : PointDirection | LineMassCondition B F q.1 q.2} := by
  classical
  have hpos : MeasurableSet {q : PointDirection | 0<lineMass F (lineParameterMap q)} :=
    measurableSet_lt measurable_const ((measurable_lineMass F hF).comp measurable_lineParameterMap)
  have he : {q : PointDirection | LineMassCondition B F q.1 q.2}=
      directionPatchᶜ ∪ ((lineParameterMap ⁻¹' B)ᶜ ∪
        {q : PointDirection | 0<lineMass F (lineParameterMap q)}) := by
    ext q
    simp only [LineMassCondition,directionPatch,lineParameterMap,Set.mem_setOf_eq,
      Set.mem_union,Set.mem_compl_iff,Set.mem_preimage,imp_iff_not_or]
  rw [he]
  exact directionPatch_isOpen.measurableSet.compl.union
    ((hB.preimage measurable_lineParameterMap).compl.union hpos)

/-- The needed actual positive line mass for BOTH legs is derived from the
nearby-line mass statement, with the midpoint evaluated inside the AE scope. -/
theorem ae_both_legs_line_mass_of_ae_lines
    (B : Set LineData) (hB : MeasurableSet B)
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hmass : ∀ᵐ l ∂((volume : Measure LineData).restrict B),0<lineMass F l) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,
        LineMassCondition B F p v ∧
          LineMassCondition B F (H3CoordinateIdentification.rightFlow v 1 p) w := by
  have hp := ae_point_ae_direction_of_ae_lines B hB (fun l => 0<lineMass F l) hmass
  exact ae_both_legs_of_ae_point_direction (LineMassCondition B F)
    (measurableSet_LineMassCondition B hB F hF) hp

/-- The actual localized surface witness pays both leg mass inputs. The open
line family and AE exceptional configurations may depend on the selected O. -/
theorem localized_both_legs_line_mass
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (q : RectangleCode) (A : Set PairData) (pair : PairData) (t lambda : ℝ)
    (hw : LocalizedPhaseWitness E q A pair t lambda)
    (O : Set CoordinatePoint) (hOo : IsOpen O) (hqO : phi pair t lambda∈O) :
    ∃B : Set LineData,IsOpen B ∧ transverseLine pair t lambda∈B ∧
      ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
        ∀ᵐ w : Horizontal ∂volume,
          LineMassCondition B (phasePick E q.2.1∩O) p v ∧
            LineMassCondition B (phasePick E q.2.1∩O)
              (H3CoordinateIdentification.rightFlow v 1 p) w := by
  obtain ⟨B,hB,hb,hmass⟩ := hw.2.2.2.2.2 O hOo hqO
  have hFm : MeasurableSet (phasePick E q.2.1∩O) := by
    apply MeasurableSet.inter ?_ hOo.measurableSet
    unfold phasePick
    split <;> first | exact hE | exact hE.compl
  exact ⟨B,hB,hb,ae_both_legs_line_mass_of_ae_lines B hB.measurableSet
    (phasePick E q.2.1∩O) hFm hmass⟩

end
end RicciVerification.H3TwoLegLineMassTransfer

#print axioms RicciVerification.H3TwoLegLineMassTransfer.ae_second_leg_of_ae_point_direction
#print axioms RicciVerification.H3TwoLegLineMassTransfer.ae_both_legs_of_ae_point_direction
#print axioms RicciVerification.H3TwoLegLineMassTransfer.lineMass
#print axioms RicciVerification.H3TwoLegLineMassTransfer.measurable_lineMass
#print axioms RicciVerification.H3TwoLegLineMassTransfer.measurable_lineParameterMap
#print axioms RicciVerification.H3TwoLegLineMassTransfer.LineMassCondition
#print axioms RicciVerification.H3TwoLegLineMassTransfer.measurableSet_LineMassCondition
#print axioms RicciVerification.H3TwoLegLineMassTransfer.ae_both_legs_line_mass_of_ae_lines
#print axioms RicciVerification.H3TwoLegLineMassTransfer.localized_both_legs_line_mass
