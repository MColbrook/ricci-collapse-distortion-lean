module

public import RicciVerification.PhaseOpenInclusion
public import RicciVerification.HeisenbergSymmetricMeasure
public import RicciVerification.HeisenbergConvexPhaseClassification
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Logic.Equiv.Set

/-! Actual essential-phase transport and conditional symmetric-coordinate classification.

This is an authorized, exclusive, unexecuted draft authored by the Codex AI
agent source_inventory. The author participated in earlier planning/source
reviews and authored the conditional separation/classification suppliers. The
author is excluded from independent complete-body reviews of this authored
module. No Lean, SSH, native checks, native logs or Comparator were run by the
author.

The generic phase theorem uses a genuine homeomorphism e, actual measures mu
and nu, open-set measurability on both spaces, and explicit measure-preserving
proofs for e and its inverse. It proves
phaseInterior nu (e '' E) = e '' phaseInterior mu E
for ARBITRARY E, with no measurability, null-measurability, finite-measure,
regularity, Lindelof or phase-coverage premise on E. The proof derives a local
open null-neighborhood characterization from actual restricted-measure support,
then transports the null difference. No support-map identity is assumed.
Both MP proofs also construct a genuine measurable equivalence, so the needed
image-measure formula is valid for arbitrary sets.

The actual symmetric-coordinate wrappers construct both MP hypotheses from
HeisenbergSymmetricMeasure. The final OPTIONAL classification wrapper retains
explicit convexity of BOTH actual essential phases of toSymmetric '' E and AE
coverage by those phases. Its conclusion concerns RAW E and has the form
E AE {x | c < f (toSymmetric x)}, allowing a central coefficient in f.
It assumes no convexity in raw nonsymmetric z coordinates. All natural ranks,
including zero, and arbitrary E are included.

The support/neighborhood/restriction APIs retain Jon Bannon's, Jireh Loreaux's,
Johannes Holzl's, Mario Carneiro's and the pinned original Mathlib contributors'
Apache 2.0 attribution through EssentialPhase and PhaseOpenInclusion. The
canonical measure-preserving and measurable-equivalence APIs retain Yury
Kudryashov's and the original contributors' attribution. Symmetric coordinates,
product measures and symmetric MP retain their separately credited owned
mathematical-draft/primary provenance and original canonical credits. The
conditional convex classifier retains its explicit source_inventory AI
authorship and separately stated geometric Hahn--Banach credits.

This proves transport and a CONDITIONAL classification application. It derives
neither the convexity nor AE coverage hypotheses from horizontal monotonicity,
and asserts no corrected-pointed-line Fubini/incidence theorem, CK propagation,
restriction of the central coefficient, or Naor--Young endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace RicciVerification.EssentialPhaseTransport
noncomputable section
open EssentialPhase

section Generic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y]
  [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

/-- Local null neighborhoods characterize the actual essential interior.
This avoids any global null-error or Lindelof hypothesis. -/
theorem mem_phaseInterior_iff_exists_open_sdiff_null
    (μ : Measure X) (E : Set X) (x : X) :
    x ∈ phaseInterior μ E ↔
      ∃U : Set X,IsOpen U ∧ x ∈ U ∧ μ (U \ E) = 0 := by
  constructor
  · intro hx
    change x ∉ (μ.restrict Eᶜ).support at hx
    obtain ⟨N,hN,hNullN⟩ := Measure.notMem_support_iff_exists.mp hx
    obtain ⟨U,hUN,hUo,hxU⟩ := mem_nhds_iff.mp hN
    refine ⟨U,hUo,hxU,?_⟩
    have hzU : (μ.restrict Eᶜ) U = 0 := measure_mono_null hUN hNullN
    rw [Measure.restrict_apply hUo.measurableSet] at hzU
    change μ (U ∩ Eᶜ) = 0
    exact hzU
  · rintro ⟨U,hUo,hxU,hNull⟩
    exact PhaseOpenInclusion.open_subset_phaseInterior_of_sdiff_null μ E U hUo hNull hxU

/-- Both measurable directions build an actual measurable equivalence; its
arbitrary-set image measure equation needs no measurability of S. -/
theorem measure_image_homeomorph (e : X ≃ₜ Y) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) (S : Set X) :
    ν (e '' S) = μ S := by
  let em : X ≃ᵐ Y :=
    { toEquiv := e.toEquiv
      measurable_toFun := he.measurable
      measurable_invFun := hi.measurable }
  have hem : MeasurePreserving em μ ν := he
  have hmeasure := hem.measure_preimage_equiv (e '' S)
  have hpre : em ⁻¹' (e '' S) = S := e.preimage_image S
  rw [hpre] at hmeasure
  exact hmeasure.symm

theorem image_phaseInterior_subset (e : X ≃ₜ Y) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) (E : Set X) :
    e '' phaseInterior μ E ⊆ phaseInterior ν (e '' E) := by
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨U,hUo,hxU,hNull⟩ :=
    (mem_phaseInterior_iff_exists_open_sdiff_null μ E x).mp hx
  apply (mem_phaseInterior_iff_exists_open_sdiff_null ν (e '' E) (e x)).mpr
  refine ⟨e '' U,e.isOpenMap U hUo,⟨x,hxU,rfl⟩,?_⟩
  rw [←Set.image_sdiff e.injective,measure_image_homeomorph e μ ν he hi]
  exact hNull

/-- Exact transport of the actual essential interior for arbitrary E. -/
theorem phaseInterior_image (e : X ≃ₜ Y) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) (E : Set X) :
    phaseInterior ν (e '' E) = e '' phaseInterior μ E := by
  apply subset_antisymm
  · intro y hy
    have hmem : e.symm y ∈ phaseInterior μ (e.symm '' (e '' E)) :=
      image_phaseInterior_subset e.symm ν μ hi he (e '' E) ⟨y,hy,rfl⟩
    have hset : e.symm '' (e '' E) = E := e.toEquiv.symm_image_image E
    have hback : e.symm y ∈ phaseInterior μ E := by
      simpa only [hset] using hmem
    exact ⟨e.symm y,hback,e.apply_symm_apply y⟩
  · exact image_phaseInterior_subset e μ ν he hi E

/-- Opposite-phase transport, including the actual image-complement identity. -/
theorem phaseInterior_compl_image (e : X ≃ₜ Y) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) (E : Set X) :
    phaseInterior ν (e '' E)ᶜ = e '' phaseInterior μ Eᶜ := by
  have h := phaseInterior_image e μ ν he hi Eᶜ
  rwa [e.image_compl E] at h

/-- AE pullback through an actual MP map; the predicate need not be measurable. -/
theorem ae_comp_of_measurePreserving {f : X → Y} {μ : Measure X} {ν : Measure Y}
    (hf : MeasurePreserving f μ ν) {P : Y → Prop} (hP : ∀ᵐ y ∂ν,P y) :
    ∀ᵐ x ∂μ,P (f x) := by
  apply ae_iff.mpr
  exact hf.preimage_null (ae_iff.mp hP)

/-- AE coverage is transported, not supplied as a conclusion without its source premise. -/
theorem ae_phase_cover_image (e : X ≃ₜ Y) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) (E : Set X)
    (hcover : ∀ᵐ x ∂μ,x ∈ phaseInterior μ E ∪ phaseInterior μ Eᶜ) :
    ∀ᵐ y ∂ν,y ∈ phaseInterior ν (e '' E) ∪ phaseInterior ν (e '' E)ᶜ := by
  have hback := ae_comp_of_measurePreserving hi hcover
  filter_upwards [hback] with y hy
  rw [phaseInterior_image e μ ν he hi E,phaseInterior_compl_image e μ ν he hi E]
  rcases hy with hyU | hyV
  · exact Or.inl ⟨e.symm y,hyU,e.apply_symm_apply y⟩
  · exact Or.inr ⟨e.symm y,hyV,e.apply_symm_apply y⟩

/-- Actual AE equality of an image gives the raw-set equality with its preimage. -/
theorem ae_eq_of_image_ae_eq (e : X ≃ₜ Y) (μ : Measure X) (ν : Measure Y)
    (he : MeasurePreserving e μ ν) (E : Set X) (F : Set Y)
    (h : e '' E =ᵐ[ν] F) : E =ᵐ[μ] e ⁻¹' F := by
  have hpull := ae_comp_of_measurePreserving he h
  filter_upwards [hpull] with x hx
  change x ∈ E ↔ e x ∈ F
  have hxE : e x ∈ e '' E ↔ x ∈ E := by
    constructor
    · rintro ⟨z,hz,hzx⟩
      exact (e.injective hzx) ▸ hz
    · intro hxE
      exact ⟨x,hxE,rfl⟩
  exact hxE.symm.trans hx

end Generic

open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates HeisenbergSymmetricMeasure

/-- Both MP hypotheses are instantiated by the actual symmetric coordinate maps. -/
theorem symmetric_phaseInterior_image {m : ℕ} (E : Set (CoordinateSpace m)) :
    phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E) =
      toSymmetric '' phaseInterior (volume : Measure (CoordinateSpace m)) E :=
  phaseInterior_image (symmetricCoordinateHomeomorph m) volume volume
    (toSymmetric_measurePreserving m) (fromSymmetric_measurePreserving m) E

theorem symmetric_opposite_phaseInterior_image {m : ℕ} (E : Set (CoordinateSpace m)) :
    phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E)ᶜ =
      toSymmetric '' phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ :=
  phaseInterior_compl_image (symmetricCoordinateHomeomorph m) volume volume
    (toSymmetric_measurePreserving m) (fromSymmetric_measurePreserving m) E

theorem symmetric_ae_phase_cover_image {m : ℕ} (E : Set (CoordinateSpace m))
    (hcover : ∀ᵐ x : CoordinateSpace m ∂volume,
      x ∈ phaseInterior (volume : Measure (CoordinateSpace m)) E ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) Eᶜ) :
    ∀ᵐ y : CoordinateSpace m ∂volume,
      y ∈ phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E) ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E)ᶜ :=
  ae_phase_cover_image (symmetricCoordinateHomeomorph m) volume volume
    (toSymmetric_measurePreserving m) (fromSymmetric_measurePreserving m) E hcover

/-- Conditional classification is applied to the SYMMETRIC IMAGE, then pulled
back to raw coordinates. Convexity and AE coverage remain explicit premises. -/
theorem raw_ae_classification_of_symmetric_convex_phases {m : ℕ}
    (E : Set (CoordinateSpace m))
    (hOneConv : Convex ℝ
      (phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E)))
    (hZeroConv : Convex ℝ
      (phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E)ᶜ))
    (hcover : ∀ᵐ y : CoordinateSpace m ∂volume,
      y ∈ phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E) ∪
        phaseInterior (volume : Measure (CoordinateSpace m)) (toSymmetric '' E)ᶜ) :
    E =ᵐ[volume] (∅ : Set (CoordinateSpace m)) ∨
      E =ᵐ[volume] (univ : Set (CoordinateSpace m)) ∨
      ∃ (f : CoordinateSpace m →L[ℝ] ℝ) (c : ℝ),f ≠ 0 ∧
        E =ᵐ[volume] {x | c < f (toSymmetric x)} := by
  have hclass := HeisenbergConvexPhaseClassification.ae_empty_or_univ_or_halfspace_of_convex_phases
    (toSymmetric '' E) hOneConv hZeroConv hcover
  rcases hclass with hEmpty | hFull | ⟨f,c,hf,hHalf⟩
  · left
    have hpull := ae_eq_of_image_ae_eq (symmetricCoordinateHomeomorph m) volume volume
      (toSymmetric_measurePreserving m) E (∅ : Set (CoordinateSpace m)) hEmpty
    simpa only [Set.preimage_empty] using hpull
  · right
    left
    have hpull := ae_eq_of_image_ae_eq (symmetricCoordinateHomeomorph m) volume volume
      (toSymmetric_measurePreserving m) E (univ : Set (CoordinateSpace m)) hFull
    simpa only [Set.preimage_univ] using hpull
  · right
    right
    refine ⟨f,c,hf,?_⟩
    exact ae_eq_of_image_ae_eq (symmetricCoordinateHomeomorph m) volume volume
      (toSymmetric_measurePreserving m) E {y : CoordinateSpace m | c < f y} hHalf

end
end RicciVerification.EssentialPhaseTransport

#print axioms RicciVerification.EssentialPhaseTransport.mem_phaseInterior_iff_exists_open_sdiff_null
#print axioms RicciVerification.EssentialPhaseTransport.measure_image_homeomorph
#print axioms RicciVerification.EssentialPhaseTransport.image_phaseInterior_subset
#print axioms RicciVerification.EssentialPhaseTransport.phaseInterior_image
#print axioms RicciVerification.EssentialPhaseTransport.phaseInterior_compl_image
#print axioms RicciVerification.EssentialPhaseTransport.ae_comp_of_measurePreserving
#print axioms RicciVerification.EssentialPhaseTransport.ae_phase_cover_image
#print axioms RicciVerification.EssentialPhaseTransport.ae_eq_of_image_ae_eq
#print axioms RicciVerification.EssentialPhaseTransport.symmetric_phaseInterior_image
#print axioms RicciVerification.EssentialPhaseTransport.symmetric_opposite_phaseInterior_image
#print axioms RicciVerification.EssentialPhaseTransport.symmetric_ae_phase_cover_image
#print axioms RicciVerification.EssentialPhaseTransport.raw_ae_classification_of_symmetric_convex_phases
