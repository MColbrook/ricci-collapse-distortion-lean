module

public import RicciVerification.H3OpenPhaseLineMass
public import RicciVerification.H3TwoLegPhaseForcing
import Mathlib.Tactic.Linarith

/-! Forward rigidity of actual essential-boundary points on nonzero-X lines.

Primary Codex AI authored these assemblies. An ACTUAL ambient essential phase
first supplies nearby-line mass in a strictly controlled physical-X window
through H3OpenPhaseLineMass. The separately attributed mathematical_review
H3TwoLegPhaseForcing proof constructs the open leg region and pays endpoint
phase propagation, including the actual opposite-support backtrack.

The first two theorems retain actual nested-AE four-pointed flags explicitly;
those flags are the existing all-direction zero-defect/pointed suppliers'
consequences, not phase coverage or a propagation conclusion. A reference time
in an actual ambient phase propagates to a later supported segment/ray with
all line-mass and geometric premises discharged. The last two proofs use only
these actual propagations and the definitions of the two restricted supports.

LineData parametrizes nonzero-X horizontal lines. Given two distinct boundary
times p<q, the conclusion here covers physical times x>=p. Reversing orientation
requires the actual half-turn symmetry under separate construction; no
all-horizontal-line or full CK classification is asserted by this file.
No AE ambient phase coverage, boundary plane or NY estimate is assumed.
All owned/canonical provenance remains in the imported suppliers. Elementary
order/topology APIs retain the pinned Mathlib original Apache 2.0 notices.
This is AI-authored work; independent source reviews are separate records.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3ForwardBoundaryRigidity
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart EssentialPhase
  H3OpenPhaseLineMass H3TwoLegPhaseForcing

/-- Same supported phase propagates forward from p through z before t. -/
theorem forward_segment_of_phaseInterior
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w)
    (l : LineData) (p z t : ℝ) (hpz : p<z) (hzt : z<t)
    (hp : linePoint l p∈phaseSupport (volume : Measure CoordinatePoint) F)
    (ht : linePoint l t∈phaseInterior (volume : Measure CoordinatePoint) F) :
    linePoint l z∈phaseInterior (volume : Measure CoordinatePoint) F := by
  let a : ℝ := (z+t)/2
  let b : ℝ := t+1
  obtain ⟨W,lo,hi,hW,hl,halo,hlot,hthi,hhib,hmass⟩ :=
    exists_nearby_line_mass_of_phaseInterior F hF l t a b ht
      (by dsimp only [a];linarith only [hzt]) (by dsimp only [b];linarith)
  let mid : ℝ := (p+z)/2
  have horder : referenceOrder false p mid z lo hi := by
    change lo<hi ∧ p<mid ∧ mid<z ∧ z<lo
    dsimp only [mid,a,b] at *
    constructor
    · exact hlot.trans hthi
    · constructor
      · linarith only [hpz]
      · constructor
        · linarith only [hpz]
        · linarith only [hzt,halo]
  exact reference_endpoint_phase_of_nearby_line_mass F hF false W hW l hl
    p mid z lo hi horder hp hmass hflags

/-- Opposite support propagates beyond the phase window by the ACTUAL
backtracking route p -> mid -> z, with p<lo<hi<z<mid. -/
theorem forward_ray_of_opposite_support
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w)
    (l : LineData) (p t z : ℝ) (hpt : p<t) (htz : t<z)
    (hp : linePoint l p∈phaseSupport (volume : Measure CoordinatePoint) Fᶜ)
    (ht : linePoint l t∈phaseInterior (volume : Measure CoordinatePoint) F) :
    linePoint l z∈phaseInterior (volume : Measure CoordinatePoint) F := by
  let a : ℝ := (p+t)/2
  let b : ℝ := (t+z)/2
  obtain ⟨W,lo,hi,hW,hl,halo,hlot,hthi,hhib,hmass⟩ :=
    exists_nearby_line_mass_of_phaseInterior F hF l t a b ht
      (by dsimp only [a];linarith only [hpt])
      (by dsimp only [b];linarith only [htz])
  let mid : ℝ := z+1
  have horder : referenceOrder true p mid z lo hi := by
    change lo<hi ∧ p<lo ∧ hi<z ∧ z<mid
    dsimp only [mid,a,b] at *
    constructor
    · exact hlot.trans hthi
    · constructor
      · linarith only [hpt,halo]
      · constructor
        · linarith only [htz,hhib]
        · linarith
  exact reference_endpoint_phase_of_nearby_line_mass F hF true W hW l hl
    p mid z lo hi horder hp hmass hflags

/-- Any essential phase strictly after the earlier boundary point contradicts
the second boundary point, whichever side of it that phase lies on. -/
theorem boundary_forbids_forward_phase
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w)
    (l : LineData) (p q : ℝ) (hpq : p<q)
    (hp : linePoint l p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (hq : linePoint l q∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (x : ℝ) (hpx : p<x) :
    linePoint l x∉phaseInterior (volume : Measure CoordinatePoint) F := by
  intro hx
  rcases lt_trichotomy x q with hxq|he|hqx
  · have hqI := forward_ray_of_opposite_support F hF hflags l p x q hpx hxq hp.2 hx
    exact hqI hq.2
  · subst x
    exact hx hq.2
  · have hqI := forward_segment_of_phaseInterior F hF hflags l p q x hpq hqx hp.1 hx
    exact hqI hq.2

/-- The actual essential boundary contains this forward ray. Reverse-X
orientation and zero-X horizontal lines remain separately stated obligations. -/
theorem boundary_contains_forward_ray
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w)
    (hflagsC : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags Fᶜ x v w)
    (l : LineData) (p q : ℝ) (hpq : p<q)
    (hp : linePoint l p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (hq : linePoint l q∈phaseBoundary (volume : Measure CoordinatePoint) F) :
    ∀x : ℝ,p≤x → linePoint l x∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  intro x hpx
  rcases eq_or_lt_of_le hpx with he|hpx'
  · simpa only [←he] using hp
  · by_contra hx
    have hu : linePoint l x∈phaseInterior (volume : Measure CoordinatePoint) F ∪
        phaseInterior (volume : Measure CoordinatePoint) Fᶜ := by
      rw [←compl_phaseBoundary]
      exact hx
    rcases hu with hf|hfc
    · exact boundary_forbids_forward_phase F hF hflags l p q hpq hp hq x hpx' hf
    · have hpC : linePoint l p∈phaseBoundary (volume : Measure CoordinatePoint) Fᶜ := by
        change linePoint l p∈phaseSupport volume Fᶜ ∩ phaseSupport volume Fᶜᶜ
        exact ⟨hp.2,by simpa only [compl_compl] using hp.1⟩
      have hqC : linePoint l q∈phaseBoundary (volume : Measure CoordinatePoint) Fᶜ := by
        change linePoint l q∈phaseSupport volume Fᶜ ∩ phaseSupport volume Fᶜᶜ
        exact ⟨hq.2,by simpa only [compl_compl] using hq.1⟩
      exact boundary_forbids_forward_phase Fᶜ hF.compl hflagsC l p q hpq hpC hqC x hpx' hfc

end
end RicciVerification.H3ForwardBoundaryRigidity

#print axioms RicciVerification.H3ForwardBoundaryRigidity.forward_segment_of_phaseInterior
#print axioms RicciVerification.H3ForwardBoundaryRigidity.forward_ray_of_opposite_support
#print axioms RicciVerification.H3ForwardBoundaryRigidity.boundary_forbids_forward_phase
#print axioms RicciVerification.H3ForwardBoundaryRigidity.boundary_contains_forward_ray
