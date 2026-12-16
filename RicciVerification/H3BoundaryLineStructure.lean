module

public import RicciVerification.H3BoundaryHorizontalNeighbor
public import RicciVerification.H3BoundaryLineRigidity
public import RicciVerification.H3SupportedLinePhasePropagation
import Mathlib.Tactic.NormNum

/-! Actual H3 boundary-line structure from the original zero-defect premise.

Primary Codex AI authored these assemblies. The strong fixed-direction
pointed supplier is transported by the source_inventory AI's exact rank-one
identification and complement/four-flag proofs. The mathematical_review AI's
actual quarter-turn and half-turn arguments prove line rigidity in EVERY
horizontal direction, including zero X speed. Primary's actual punctured-plane
argument supplies a distinct horizontal boundary neighbor at each boundary
point. Thus the actual essential boundary is a union of whole horizontal
lines; its complement is nonempty by the independently supplied actual
positive-family/phase-interior argument.

The final wrapper retains only measurable E and the actual all-directions,
all-boxes, all-strictly-ordered-real-times zero-defect premise. Neither line
existence, whole-line closure, properness nor essential-phase nonemptiness is
assumed there. Closedness follows from the two actual restricted supports.
This pays boundary structural steps, not plane containment/equality, AE
halfspace classification, H5 classification or the quantitative NY inequality.

All imported owned authorship, original pinned Mathlib support/topology/MP
notices and canonical reuse credits remain recorded in their files. No human
review is claimed; independent AI review and native acceptance are separate
records. These proofs reuse actual previously checked suppliers, without
new source axioms or native-execution trust.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3BoundaryLineStructure
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart EssentialPhase
  H3SupportedLinePhasePropagation H3BoundaryLineRigidity H3BoundaryHorizontalNeighbor

/-- Both original pointed four-flag predicates are derived, not assumed. -/
theorem both_fourFlags_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    FourFlagsAE E ∧ FourFlagsAE Eᶜ := by
  have hc : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood Eᶜ v p :=
    fun v => (hpg v).mono (fun p hp => pointedGood_compl E v p hp)
  exact ⟨ae_fourGoodFlags_of_pointedGood E hE hpg,
    ae_fourGoodFlags_of_pointedGood Eᶜ hE.compl hc⟩

/-- Exact two-point horizontal-line closure, with both flag inputs discharged. -/
theorem boundary_line_closed_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p)
    (p : CoordinatePoint) (v : Horizontal) (hv : v≠0)
    (s t : ℝ) (hst : s≠t)
    (hs : H3CoordinateIdentification.rightFlow v s p∈phaseBoundary volume E)
    (ht : H3CoordinateIdentification.rightFlow v t p∈phaseBoundary volume E) :
    ∀u : ℝ,H3CoordinateIdentification.rightFlow v u p∈phaseBoundary volume E := by
  obtain ⟨hf,hfc⟩ := both_fourFlags_of_pointedGood E hE hpg
  exact boundary_contains_whole_horizontal_flow E hE hf hfc p v hv s t hst hs ht

/-- Every actual boundary point lies on a whole actual horizontal boundary
line, rather than merely on a line with one supported endpoint. -/
theorem boundary_union_lines_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∀p : CoordinatePoint,p∈phaseBoundary volume E →
      ∃v : Horizontal,v≠0 ∧
        ∀t : ℝ,H3CoordinateIdentification.rightFlow v t p∈phaseBoundary volume E := by
  obtain ⟨hf,hfc⟩ := both_fourFlags_of_pointedGood E hE hpg
  intro p hp
  obtain ⟨v,hv,hvG⟩ := exists_boundary_horizontal_neighbor E hE hf hfc p hp
  have hp0 : H3CoordinateIdentification.rightFlow v 0 p∈phaseBoundary volume E := by
    rw [H3TwoLegPhaseForcing.rightFlow_zero]
    exact hp
  exact ⟨v,hv,boundary_contains_whole_horizontal_flow E hE hf hfc p v hv
    0 1 (by norm_num) hp0 hvG⟩

/-- Properness follows from the DERIVED nonempty ambient essential phase. -/
theorem boundary_proper_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    phaseBoundary (volume : Measure CoordinatePoint) E≠Set.univ := by
  intro hfull
  rcases phaseInterior_or_compl_nonempty E hE hpg with ⟨p,hp⟩|⟨p,hp⟩
  · have hb : p∈phaseBoundary (volume : Measure CoordinatePoint) E := by
      rw [hfull]
      exact mem_univ p
    exact hp hb.2
  · have hb : p∈phaseBoundary (volume : Measure CoordinatePoint) E := by
      rw [hfull]
      exact mem_univ p
    have hn : p∉phaseSupport (volume : Measure CoordinatePoint) E := by
      simpa only [phaseInterior,compl_compl,Set.mem_compl_iff] using hp
    exact hn hb.1

/-- Original actual zero defects imply a closed proper boundary that is a union
of actual whole horizontal lines. All directions include the zero-X case. -/
theorem boundary_structure_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    IsClosed (phaseBoundary (volume : Measure CoordinatePoint) E) ∧
      phaseBoundary (volume : Measure CoordinatePoint) E≠Set.univ ∧
        ∀p : CoordinatePoint,p∈phaseBoundary volume E →
          ∃v : Horizontal,v≠0 ∧
            ∀t : ℝ,H3CoordinateIdentification.rightFlow v t p∈phaseBoundary volume E := by
  have hpg := ae_pointedGood_of_zero_box_defects E hE hzero
  exact ⟨phaseBoundary_isClosed volume E,boundary_proper_of_pointedGood E hE hpg,
    boundary_union_lines_of_pointedGood E hE hpg⟩

end
end RicciVerification.H3BoundaryLineStructure

#print axioms RicciVerification.H3BoundaryLineStructure.both_fourFlags_of_pointedGood
#print axioms RicciVerification.H3BoundaryLineStructure.boundary_line_closed_of_pointedGood
#print axioms RicciVerification.H3BoundaryLineStructure.boundary_union_lines_of_pointedGood
#print axioms RicciVerification.H3BoundaryLineStructure.boundary_proper_of_pointedGood
#print axioms RicciVerification.H3BoundaryLineStructure.boundary_structure_of_zero_box_defects
