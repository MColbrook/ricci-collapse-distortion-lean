module

public import RicciVerification.H3TwoLegPhaseForcing
public import RicciVerification.H3IncidenceLocalizedLineMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Actual supported-line propagation from localized incidence phase mass.

Author: source_inventory Codex AI, exclusively authorized to author this NEW
assembly module. The author previously participated in CK research and upstream
reviews and authored the separate real-line, essential-phase transport, X-chart,
pointed-flag and phase-rectangle/uniformization suppliers. The author is excluded
from independent review of these new bodies. No Lean, SSH, native execution,
native logs or Comparator was used by the author.

The deterministic two-leg forcing arguments are separately attributed to the
mathematical_review draft and primary elaboration fixes. Actual localized
surface-to-line mass, coordinate identification and moving-base line transfer
retain their primary and separately credited mathematical/reuse provenance.
Canonical support, restricted measures, finite products, AE transport/Fubini
and topology retain their pinned Mathlib Apache 2.0 notices, including Jon
Bannon, Jireh Loreaux, Johannes Hoelzl, Mario Carneiro, Floris van Doorn and
the original contributors.

The actual strong premise is: for EVERY horizontal direction, AE basepoints
satisfy no alternation AND the matching actual/relative phase flag. Complement
and phase selection preserve it. The finite-Pi coordinate equivalence then
derives nested-AE FOUR flags; none is assumed separately in the final assembly.

A LocalizedPhaseWitness supplies positive mass of the chosen phase in EVERY
open neighborhood of the actual transverse reference point. Physical-X slabs
turn that conclusion into the literal witnessMass required by the forcing
theorem. For p<z<q0x, the same-support route has midpoint (p+z)/2 and window
((z+q0x)/2,q0x+1). For p<q0x<z, the opposite-support route backtracks through
z+1 and uses window ((p+q0x)/2,(q0x+z)/2). All route, mass and four-flag premises
are derived from the stated actual inputs.

Full support of volume gives support(F) UNION support(F complement)=univ.
Applied at q0x-1 this proves that the chosen ambient essential phase has a
point. This is NOT ambient phase coverage/density, convexity, the full CK
classification, an arbitrary fixed-start null pullback or the NY endpoint.
The zero-box-defect wrapper retains all directions, boxes and strictly ordered
real times and derives the strong pointed-good premise through the actual
coordinate equivalence.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace RicciVerification.H3SupportedLinePhasePropagation
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3IncidencePhaseRectangles
  H3IncidencePhaseUniformization H3IncidenceRuledSurface
  H3TransverseIncidenceIntersection H3IncidenceLocalizedLineMass
  H3TwoLegPhaseForcing EssentialPhase
attribute [local instance] Classical.propDecidable

theorem lineCut_compl (E : Set CoordinatePoint) (v : Horizontal) (x : CoordinatePoint) :
    H3CoordinateIdentification.lineCut Eᶜ v x=
      (H3CoordinateIdentification.lineCut E v x)ᶜ := by
  ext t
  rfl

theorem phaseGoodAtTime_compl_iff (E : Set CoordinatePoint) (v : Horizontal)
    (x : CoordinatePoint) (t : ℝ) :
    H3CoordinateIdentification.phaseGoodAtTime Eᶜ v x t ↔
      H3CoordinateIdentification.phaseGoodAtTime E v x t := by
  simp only [H3CoordinateIdentification.phaseGoodAtTime,lineCut_compl,
    Set.mem_compl_iff,compl_compl]
  tauto

theorem pointedGood_compl (E : Set CoordinatePoint) (v : Horizontal)
    (x : CoordinatePoint) (h : H3CoordinateIdentification.pointedGood E v x) :
    H3CoordinateIdentification.pointedGood Eᶜ v x := by
  refine ⟨?_,(phaseGoodAtTime_compl_iff E v x 0).mpr h.2⟩
  rw [lineCut_compl]
  exact RealAENoAlternation.aeNoAlternation_compl h.1

theorem measurableSet_phasePick (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (b : Bool) : MeasurableSet (phasePick E b) := by
  cases b
  · change MeasurableSet Eᶜ
    exact hE.compl
  · change MeasurableSet E
    exact hE

theorem ae_pointedGood_phasePick (E : Set CoordinatePoint)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x) (b : Bool) :
    ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood (phasePick E b) v x := by
  cases b
  · change ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood Eᶜ v x
    intro v
    filter_upwards [hpg v] with x hx
    exact pointedGood_compl E v x hx
  · exact hpg

/-- The generic finite-Pi AE theorem is instantiated through actual coordinates,
with the direction fixed BEFORE pulling back AE basepoints. -/
theorem ae_fourGoodFlags_of_pointedGood (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood F v x) :
    ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w := by
  let E0 : Set (HeisenbergCoordinateMeasure.CoordinateSpace 1) :=
    H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' F
  have hE0 : MeasurableSet E0 :=
    hF.preimage H3CoordinateIdentification.coordinateLinearEquiv.continuous.measurable
  have hmono : ∀ᵐ v ∂(volume : Measure (HeisenbergCoordinateMeasure.HorizontalSpace 1)),
      ∀ᵐ x ∂(volume : Measure (HeisenbergCoordinateMeasure.CoordinateSpace 1)),
        RealAENoAlternation.AENoAlternation
          (HeisenbergHorizontalLineNoAlternation.lineCut E0 v x) := by
    apply Filter.Eventually.of_forall
    intro v
    have hpull := (H3CoordinateIdentification.ae_coordinate_iff
      (fun x => H3CoordinateIdentification.pointedGood F
        (H3CoordinateIdentification.horizontalLinearEquiv v) x)).mp
          (hpg (H3CoordinateIdentification.horizontalLinearEquiv v))
    filter_upwards [hpull] with x hx
    change RealAENoAlternation.AENoAlternation
      (HeisenbergHorizontalLineNoAlternation.lineCut
        (H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' F) v x)
    rw [H3CoordinateIdentification.lineCut_identification]
    exact hx.1
  have hflags := H3CoordinateIdentification.ae_fourGoodFlags_image_of_noAlternation E0 hE0 hmono
  have himage : H3CoordinateIdentification.coordinateLinearEquiv '' E0=F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      refine ⟨H3CoordinateIdentification.coordinateLinearEquiv.symm x,?_,
        H3CoordinateIdentification.coordinateLinearEquiv.apply_symm_apply x⟩
      change H3CoordinateIdentification.coordinateLinearEquiv
        (H3CoordinateIdentification.coordinateLinearEquiv.symm x)∈F
      rw [H3CoordinateIdentification.coordinateLinearEquiv.apply_symm_apply]
      exact hx
  simpa only [himage] using hflags

/-- Literal physical-X witness mass on ANY strict slab around the reference.
The AE nearby-line exception is allowed to depend on this slab. -/
theorem nearby_witnessMass_of_localized (E : Set CoordinatePoint)
    (q : RectangleCode) (A : Set PairData) (pair : PairData) (t lambda : ℝ)
    (h : LocalizedPhaseWitness E q A pair t lambda)
    (a b : ℝ) (ha : a<transverseTime pair t lambda)
    (hb : transverseTime pair t lambda<b) :
    ∃W : Set LineData,IsOpen W ∧ transverseLine pair t lambda∈W ∧
      ∀ᵐ k : LineData ∂(volume : Measure LineData).restrict W,
        0<witnessMass (phasePick E q.2.1) a b k := by
  have hpoint : phi pair t lambda∈coordinateSlab a b := by
    change (phi pair t lambda).1.1∈Ioo a b
    exact ⟨ha,hb⟩
  obtain ⟨W,hWo,hlW,hmass⟩ := h.2.2.2.2.2
    (coordinateSlab a b) (coordinateSlab_isOpen a b) hpoint
  refine ⟨W,hWo,hlW,?_⟩
  filter_upwards [hmass] with k hk
  rw [witnessMass_eq_lineMass]
  exact hk

/-- Same-phase support before the reference propagates to EVERY intermediate
endpoint. Actual line mass, flags and the open leg region are all discharged. -/
theorem supported_same_phase_before_reference
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x)
    (q : RectangleCode) (A : Set PairData) (pair : PairData) (t lambda : ℝ)
    (h : LocalizedPhaseWitness E q A pair t lambda) (p z : ℝ)
    (hpz : p<z) (hzq : z<transverseTime pair t lambda)
    (hp : linePoint (transverseLine pair t lambda) p∈
      phaseSupport (volume : Measure CoordinatePoint) (phasePick E q.2.1)) :
    linePoint (transverseLine pair t lambda) z∈
      phaseInterior (volume : Measure CoordinatePoint) (phasePick E q.2.1) := by
  let a : ℝ := (z+transverseTime pair t lambda)/2
  let b : ℝ := transverseTime pair t lambda+1
  let mid : ℝ := (p+z)/2
  have haq : a<transverseTime pair t lambda := by
    dsimp only [a]
    linarith only [hzq]
  have hqb : transverseTime pair t lambda<b := by dsimp only [b];linarith
  obtain ⟨W,hWo,hlW,hmass⟩ :=
    nearby_witnessMass_of_localized E q A pair t lambda h a b haq hqb
  have horder : referenceOrder false p mid z a b := by
    change a<b ∧ p<mid ∧ mid<z ∧ z<a
    refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [a,b,mid] <;> linarith only [hpz,hzq]
  have hF := measurableSet_phasePick E hE q.2.1
  have hpgF := ae_pointedGood_phasePick E hpg q.2.1
  have hflags := ae_fourGoodFlags_of_pointedGood (phasePick E q.2.1) hF hpgF
  have hp' : linePoint (transverseLine pair t lambda) p∈
      phaseSupport (volume : Measure CoordinatePoint) (sourcePhase (phasePick E q.2.1) false) := by
    simpa only [sourcePhase,Bool.false_eq_true,ite_false] using hp
  exact reference_endpoint_phase_of_nearby_line_mass
    (phasePick E q.2.1) hF false W hWo (transverseLine pair t lambda) hlW
    p mid z a b horder hp' hmass hflags

/-- Opposite-phase support before the reference propagates beyond it using
the actual forward-then-BACKWARD route p -> z+1 -> z. -/
theorem supported_opposite_phase_after_reference
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x)
    (q : RectangleCode) (A : Set PairData) (pair : PairData) (t lambda : ℝ)
    (h : LocalizedPhaseWitness E q A pair t lambda) (p z : ℝ)
    (hpq : p<transverseTime pair t lambda) (hqz : transverseTime pair t lambda<z)
    (hp : linePoint (transverseLine pair t lambda) p∈
      phaseSupport (volume : Measure CoordinatePoint) ((phasePick E q.2.1)ᶜ)) :
    linePoint (transverseLine pair t lambda) z∈
      phaseInterior (volume : Measure CoordinatePoint) (phasePick E q.2.1) := by
  let a : ℝ := (p+transverseTime pair t lambda)/2
  let b : ℝ := (transverseTime pair t lambda+z)/2
  let mid : ℝ := z+1
  have haq : a<transverseTime pair t lambda := by
    dsimp only [a]
    linarith only [hpq]
  have hqb : transverseTime pair t lambda<b := by
    dsimp only [b]
    linarith only [hqz]
  obtain ⟨W,hWo,hlW,hmass⟩ :=
    nearby_witnessMass_of_localized E q A pair t lambda h a b haq hqb
  have horder : referenceOrder true p mid z a b := by
    change a<b ∧ p<a ∧ b<z ∧ z<mid
    refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [a,b,mid] <;> linarith only [hpq,hqz]
  have hF := measurableSet_phasePick E hE q.2.1
  have hpgF := ae_pointedGood_phasePick E hpg q.2.1
  have hflags := ae_fourGoodFlags_of_pointedGood (phasePick E q.2.1) hF hpgF
  have hp' : linePoint (transverseLine pair t lambda) p∈
      phaseSupport (volume : Measure CoordinatePoint) (sourcePhase (phasePick E q.2.1) true) := by
    simpa only [sourcePhase,ite_true] using hp
  exact reference_endpoint_phase_of_nearby_line_mass
    (phasePick E q.2.1) hF true W hWo (transverseLine pair t lambda) hlW
    p mid z a b horder hp' hmass hflags

/-- No assumption of ambient phase coverage: only the ALWAYS valid union of
the two restricted supports is used to produce one essential-interior point. -/
theorem phaseInterior_nonempty_of_localized_witness
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x)
    (q : RectangleCode) (A : Set PairData) (pair : PairData) (t lambda : ℝ)
    (h : LocalizedPhaseWitness E q A pair t lambda) :
    (phaseInterior (volume : Measure CoordinatePoint) (phasePick E q.2.1)).Nonempty := by
  let p : ℝ := transverseTime pair t lambda-1
  let l : LineData := transverseLine pair t lambda
  let F : Set CoordinatePoint := phasePick E q.2.1
  have hF : MeasurableSet F := measurableSet_phasePick E hE q.2.1
  have hcover : linePoint l p∈phaseSupport (volume : Measure CoordinatePoint) F ∪
      phaseSupport (volume : Measure CoordinatePoint) Fᶜ := by
    rw [phaseSupport_union_compl (volume : Measure CoordinatePoint) F hF.nullMeasurableSet,
      Measure.support_eq_univ]
    exact Set.mem_univ _
  rcases hcover with hp | hp
  · refine ⟨linePoint l (p+1/2),?_⟩
    exact supported_same_phase_before_reference E hE hpg q A pair t lambda h
      p (p+1/2) (by linarith) (by dsimp only [p];linarith) hp
  · refine ⟨linePoint l (transverseTime pair t lambda+1),?_⟩
    exact supported_opposite_phase_after_reference E hE hpg q A pair t lambda h
      p (transverseTime pair t lambda+1) (by dsimp only [p];linarith) (by linarith) hp

/-- The positive family, localized witness and essential-interior point are
constructed from the actual strong pointed-good premise. -/
theorem exists_nonempty_phase_choice
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x) :
    ∃b : Bool,(phaseInterior (volume : Measure CoordinatePoint) (phasePick E b)).Nonempty := by
  obtain ⟨q,A,pair,t,lambda,h⟩ := exists_localized_witness_of_pointedGood E hE hpg
  exact ⟨q.2.1,phaseInterior_nonempty_of_localized_witness E hE hpg q A pair t lambda h⟩

theorem phaseInterior_or_compl_nonempty
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x) :
    (phaseInterior (volume : Measure CoordinatePoint) E).Nonempty ∨
      (phaseInterior (volume : Measure CoordinatePoint) Eᶜ).Nonempty := by
  obtain ⟨b,hb⟩ := exists_nonempty_phase_choice E hE hpg
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- Actual coordinate transport of the zero-defect pointed-good supplier.
There is no input assumption of a phase representative or phase coverage. -/
theorem ae_pointedGood_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    ∀v : Horizontal,∀ᵐ x : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v x := by
  intro v
  let u : HeisenbergCoordinateMeasure.HorizontalSpace 1 :=
    H3CoordinateIdentification.horizontalLinearEquiv.symm v
  have hE0 : MeasurableSet (H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E) :=
    hE.preimage H3CoordinateIdentification.coordinateLinearEquiv.continuous.measurable
  have h := HeisenbergPointedLineGoodFlags.ae_pointedGood_of_zero_defects
    (H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E) hE0 u
      (fun H s h01 h12 => hzero u H s h01 h12)
  apply (H3CoordinateIdentification.ae_coordinate_iff
    (fun x => H3CoordinateIdentification.pointedGood E v x)).mpr
  filter_upwards [h] with x hx
  have hi := (H3CoordinateIdentification.pointedGood_identification E u x).mp hx
  simpa only [u,H3CoordinateIdentification.horizontalLinearEquiv.apply_symm_apply] using hi

/-- Fully instantiated nonemptiness consequence of the universal actual
zero-box-defect premise. Neither ambient essential phase is assumed nonempty. -/
theorem phaseInterior_or_compl_nonempty_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    (phaseInterior (volume : Measure CoordinatePoint) E).Nonempty ∨
      (phaseInterior (volume : Measure CoordinatePoint) Eᶜ).Nonempty :=
  phaseInterior_or_compl_nonempty E hE (ae_pointedGood_of_zero_box_defects E hE hzero)

end
end RicciVerification.H3SupportedLinePhasePropagation

#print axioms RicciVerification.H3SupportedLinePhasePropagation.lineCut_compl
#print axioms RicciVerification.H3SupportedLinePhasePropagation.phaseGoodAtTime_compl_iff
#print axioms RicciVerification.H3SupportedLinePhasePropagation.pointedGood_compl
#print axioms RicciVerification.H3SupportedLinePhasePropagation.measurableSet_phasePick
#print axioms RicciVerification.H3SupportedLinePhasePropagation.ae_pointedGood_phasePick
#print axioms RicciVerification.H3SupportedLinePhasePropagation.ae_fourGoodFlags_of_pointedGood
#print axioms RicciVerification.H3SupportedLinePhasePropagation.nearby_witnessMass_of_localized
#print axioms RicciVerification.H3SupportedLinePhasePropagation.supported_same_phase_before_reference
#print axioms RicciVerification.H3SupportedLinePhasePropagation.supported_opposite_phase_after_reference
#print axioms RicciVerification.H3SupportedLinePhasePropagation.phaseInterior_nonempty_of_localized_witness
#print axioms RicciVerification.H3SupportedLinePhasePropagation.exists_nonempty_phase_choice
#print axioms RicciVerification.H3SupportedLinePhasePropagation.phaseInterior_or_compl_nonempty
#print axioms RicciVerification.H3SupportedLinePhasePropagation.ae_pointedGood_of_zero_box_defects
#print axioms RicciVerification.H3SupportedLinePhasePropagation.phaseInterior_or_compl_nonempty_of_zero_box_defects
