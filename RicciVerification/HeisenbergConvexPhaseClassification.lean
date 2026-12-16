module

public import RicciVerification.EssentialPhase
public import RicciVerification.HeisenbergCoordinateMeasure
public import RicciVerification.OpenConvexPhaseSeparation
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Conditional affine-halfspace classification of actual coordinate essential phases.

This is an authorized, exclusive, unexecuted draft authored by the Codex AI
agent source_inventory. The author participated in earlier planning and source
reviews and also authored OpenConvexPhaseSeparation. The author is excluded
from independent complete-body reviews of both authored drafts. No Lean, SSH,
native checks, logs or Comparator were run by this author.

Every phase below is the ACTUAL EssentialPhase.phaseInterior of the specified
set or its complement under coordinate product volume. The ambient space is
CoordinateSpace m = ((Fin m -> Real) x (Fin m -> Real)) x Real, including m=0.
No topology or measure instance is installed on raw HeisenbergPoint.

The final theorem retains convexity of BOTH actual phases and the explicit
hypothesis that their union covers almost everywhere. These hypotheses are
not derived from horizontal monotonicity, line behavior or compactness. Under
these hypotheses it proves that E is almost everywhere empty, full, or a strict
affine halfspace {x | c < f x} for a nonzero continuous real linear functional.
The nonempty-phase theorem also identifies BOTH phases exactly with the two
strict halfspaces, with the opposite phase below c and the E phase above c.

No measurability hypothesis on E is needed: the owned hereditary-Lindelof
phase-error lemmas and the explicit AE coverage first prove E equal almost
everywhere to its open positive phase. This proves null measurability, which
is then used by the actual support-based disjointness theorem. Canonical
finite-Pi/product positivity of coordinate volume supplies full support and
turns AE coverage into density. No finite measure assumption is introduced.

The owned EssentialPhase proof retains its separately recorded mathematical
AI draft and primary provenance, including Jon Bannon's and Jireh Loreaux's
support API, Josha Dekker's Lindelof theory and Johannes Holzl's and Mario
Carneiro's restriction interfaces. Coordinate product/Pi measures retain
Floris van Doorn's original Apache 2.0 attribution; real Lebesgue volume and
AE interfaces retain their pinned original contributors' attribution.
Measure.OpenPos and its dense_of_ae theorem retain Yury Kudryashov's original
Apache 2.0 attribution. OpenConvexPhaseSeparation retains its explicit AI
source_inventory authorship and the credited Bhavik Mehta/Yael Dillies and
Alexander Bentkamp/Yury Kudryashov canonical geometric proofs.

This is a CONDITIONAL ordinary-coordinate convex classification. It proves
neither the convexity/AE-coverage hypotheses for Heisenberg monotone cuts, nor
that the separating functional has zero central coefficient, nor a relative
phase/CK propagation theorem or the Naor--Young endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace RicciVerification.HeisenbergConvexPhaseClassification
noncomputable section
open EssentialPhase HeisenbergCoordinateMeasure OpenConvexPhaseSeparation

/-- Canonical real finite-Pi and product positivity, with no custom global instance. -/
theorem coordinateVolume_isOpenPosMeasure (m : ℕ) :
    (volume : Measure (CoordinateSpace m)).IsOpenPosMeasure := by
  infer_instance

/-- The actual coordinate product volume has full support in every rank. -/
theorem coordinateVolume_fullSupport (m : ℕ) :
    (volume : Measure (CoordinateSpace m)).support = univ := by
  letI : (volume : Measure (CoordinateSpace m)).IsOpenPosMeasure :=
    coordinateVolume_isOpenPosMeasure m
  exact Measure.support_eq_univ

/-- Actual phase errors are null even when the original set is not measurable. -/
theorem ae_phase_agreement {m : ℕ} (E : Set (CoordinateSpace m)) :
    ∀ᵐ x : CoordinateSpace m ∂volume,
      (x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E → x ∈ E) ∧
      (x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ → x ∉ E) := by
  classical
  have hOne : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∉ phaseInterior (volume : Measure (CoordinateSpace m)) E \ E :=
    measure_eq_zero_iff_ae_notMem.mp
      (phaseInterior_sdiff_null (volume : Measure (CoordinateSpace m)) E)
  have hZero : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∉ phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ ∩ E :=
    measure_eq_zero_iff_ae_notMem.mp
      (phaseOppositeInterior_inter_null (volume : Measure (CoordinateSpace m)) E)
  filter_upwards [hOne,hZero] with x hxOne hxZero
  constructor
  · intro hx
    by_contra hxE
    exact hxOne ⟨hx,hxE⟩
  · intro hx hxE
    exact hxZero ⟨hx,hxE⟩

/-- AE coverage by the two actual phases derives AE equality with the positive
phase; this equality is not an input. -/
theorem ae_eq_phaseInterior_of_ae_cover {m : ℕ} (E : Set (CoordinateSpace m))
    (hcover : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ) :
    E =ᵐ[volume] phaseInterior (volume : Measure (CoordinateSpace m)) E := by
  filter_upwards [hcover,ae_phase_agreement E] with x hxCover hxAgree
  constructor
  · intro hxE
    rcases hxCover with hxOne | hxZero
    · exact hxOne
    · exact False.elim (hxAgree.2 hxZero hxE)
  · exact hxAgree.1

/-- Null measurability is a consequence of AE coverage and the actual phase errors. -/
theorem nullMeasurableSet_of_ae_cover {m : ℕ} (E : Set (CoordinateSpace m))
    (hcover : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ) :
    NullMeasurableSet E (volume : Measure (CoordinateSpace m)) := by
  exact (measurableSet_phaseInterior (volume : Measure (CoordinateSpace m)) E).nullMeasurableSet.congr
    (ae_eq_phaseInterior_of_ae_cover E hcover).symm

/-- Actual coordinate full support turns the explicit AE coverage into density. -/
theorem dense_phase_union_of_ae_cover {m : ℕ} (E : Set (CoordinateSpace m))
    (hcover : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ) :
    Dense (phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
      phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ) := by
  letI : (volume : Measure (CoordinateSpace m)).IsOpenPosMeasure :=
    coordinateVolume_isOpenPosMeasure m
  exact Measure.dense_of_ae hcover

/-- With both phases nonempty, their exact halfspace forms follow from the
constructed openness, disjointness and density. The E phase is ABOVE c. -/
theorem exact_halfspaces_of_nonempty_convex_phases {m : ℕ}
    (E : Set (CoordinateSpace m))
    (hOneConv : Convex ℝ (phaseInterior (volume : Measure (CoordinateSpace m)) E))
    (hZeroConv : Convex ℝ (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ))
    (hcover : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ)
    (hOne : (phaseInterior (volume : Measure (CoordinateSpace m)) E).Nonempty)
    (hZero : (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ).Nonempty) :
    ∃ (f : CoordinateSpace m →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧
      phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ = {x | f x < c} ∧
      phaseInterior (volume : Measure (CoordinateSpace m)) E = {x | c < f x} := by
  have hdisjoint : Disjoint
      (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ)
      (phaseInterior (volume : Measure (CoordinateSpace m)) E) :=
    (phaseInteriors_disjoint (volume : Measure (CoordinateSpace m)) E
      (nullMeasurableSet_of_ae_cover E hcover) (coordinateVolume_fullSupport m)).symm
  have hdense : Dense (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ ∪
      phaseInterior (volume : Measure (CoordinateSpace m)) E) := by
    simpa only [Set.union_comm] using dense_phase_union_of_ae_cover E hcover
  exact exists_nonzero_dual_exact_halfspaces
    (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ)
    (phaseInterior (volume : Measure (CoordinateSpace m)) E)
    (phaseInterior_isOpen (volume : Measure (CoordinateSpace m)) Eᶜ)
    (phaseInterior_isOpen (volume : Measure (CoordinateSpace m)) E)
    hZeroConv hOneConv hZero hOne hdisjoint hdense

/-- Conditional classification with the empty-phase cases included. Convexity
of BOTH actual phases and their AE coverage remain explicit hypotheses. -/
theorem ae_empty_or_univ_or_halfspace_of_convex_phases {m : ℕ}
    (E : Set (CoordinateSpace m))
    (hOneConv : Convex ℝ (phaseInterior (volume : Measure (CoordinateSpace m)) E))
    (hZeroConv : Convex ℝ (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ))
    (hcover : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ) :
    E =ᵐ[volume] (∅ : Set (CoordinateSpace m)) ∨
      E =ᵐ[volume] (univ : Set (CoordinateSpace m)) ∨
      ∃ (f : CoordinateSpace m →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧
        E =ᵐ[volume] {x | c < f x} := by
  classical
  by_cases hOne : (phaseInterior (volume : Measure (CoordinateSpace m)) E).Nonempty
  · by_cases hZero : (phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ).Nonempty
    · right
      right
      obtain ⟨f,c,hf,_hZeroEq,hOneEq⟩ :=
        exact_halfspaces_of_nonempty_convex_phases E hOneConv hZeroConv hcover hOne hZero
      refine ⟨f,c,hf,?_⟩
      have hEq := ae_eq_phaseInterior_of_ae_cover E hcover
      rwa [hOneEq] at hEq
    · right
      left
      filter_upwards [hcover,ae_phase_agreement E] with x hxCover hxAgree
      constructor
      · intro _hxE
        exact mem_univ x
      · intro _hxUniv
        rcases hxCover with hxOne | hxZero
        · exact hxAgree.1 hxOne
        · exact False.elim (hZero ⟨x,hxZero⟩)
  · left
    have hOneEmpty : phaseInterior (volume : Measure (CoordinateSpace m)) E = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hOne
    simpa only [hOneEmpty] using ae_eq_phaseInterior_of_ae_cover E hcover

end
end RicciVerification.HeisenbergConvexPhaseClassification

#print axioms RicciVerification.HeisenbergConvexPhaseClassification.coordinateVolume_isOpenPosMeasure
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.coordinateVolume_fullSupport
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.ae_phase_agreement
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.ae_eq_phaseInterior_of_ae_cover
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.nullMeasurableSet_of_ae_cover
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.dense_phase_union_of_ae_cover
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.exact_halfspaces_of_nonempty_convex_phases
#print axioms RicciVerification.HeisenbergConvexPhaseClassification.ae_empty_or_univ_or_halfspace_of_convex_phases
