module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Restrict

/-! Essential phase interfaces from actual restricted-measure supports.
Null-error statements are measure statements, not pointwise membership.
No boundary-nullity, monotone classification or propagation is asserted.
This implements the explicit unexecuted mathematical_review AI draft;
its author is excluded from independent body-review counts. Reuse:
Jon Bannon/Jireh Loreaux support theory, Johannes Hölzl/Mario Carneiro
restrictions, Josha Dekker Lindelöf theory, and original Mathlib AE
contributors, preserving their pinned Apache2 attribution. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set MeasureTheory
namespace RicciVerification.EssentialPhase
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def phaseSupport (μ : Measure X) (E : Set X) : Set X := (μ.restrict E).support

def phaseInterior (μ : Measure X) (E : Set X) : Set X := (phaseSupport μ Eᶜ)ᶜ

def phaseBoundary (μ : Measure X) (E : Set X) : Set X := phaseSupport μ E ∩ phaseSupport μ Eᶜ

theorem phaseSupport_isClosed (μ : Measure X) (E : Set X) : IsClosed (phaseSupport μ E) := by
  change IsClosed (μ.restrict E).support
  exact Measure.isClosed_support

theorem phaseInterior_isOpen (μ : Measure X) (E : Set X) : IsOpen (phaseInterior μ E) := by
  exact (phaseSupport_isClosed μ Eᶜ).isOpen_compl

theorem phaseBoundary_isClosed (μ : Measure X) (E : Set X) : IsClosed (phaseBoundary μ E) := by
  exact (phaseSupport_isClosed μ E).inter (phaseSupport_isClosed μ Eᶜ)

theorem compl_phaseBoundary (μ : Measure X) (E : Set X) :
    (phaseBoundary μ E)ᶜ=phaseInterior μ E ∪ phaseInterior μ Eᶜ := by
  classical
  ext x
  simp only [phaseBoundary,phaseInterior,mem_compl_iff,mem_inter_iff,mem_union,compl_compl]
  exact not_and_or.trans or_comm

theorem phaseSupport_union_compl (μ : Measure X) (E : Set X) (hE : NullMeasurableSet E μ) :
    phaseSupport μ E ∪ phaseSupport μ Eᶜ=μ.support := by
  change (μ.restrict E).support ∪ (μ.restrict Eᶜ).support=μ.support
  rw [←Measure.support_add,Measure.restrict_add_restrict_compl₀ hE]

theorem phaseInteriors_disjoint (μ : Measure X) (E : Set X)
    (hE : NullMeasurableSet E μ) (hfull : μ.support=univ) :
    Disjoint (phaseInterior μ E) (phaseInterior μ Eᶜ) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : x∉phaseSupport μ Eᶜ := hx
  have hy' : x∉phaseSupport μ E := by simpa only [phaseInterior,compl_compl,mem_compl_iff] using hy
  have hcover : x∈phaseSupport μ E ∪ phaseSupport μ Eᶜ := by
    rw [phaseSupport_union_compl μ E hE,hfull]
    exact mem_univ x
  rcases hcover with he|hec
  · exact hy' he
  · exact hx' hec

theorem phaseInteriors_disjoint_of_isOpenPosMeasure (μ : Measure X) [μ.IsOpenPosMeasure]
    (E : Set X) (hE : MeasurableSet E) : Disjoint (phaseInterior μ E) (phaseInterior μ Eᶜ) := by
  exact phaseInteriors_disjoint μ E hE.nullMeasurableSet (Measure.support_eq_univ (μ := μ))

theorem phaseInterior_sdiff_null_of_isLindelof (μ : Measure X) (E : Set X)
    (hL : IsLindelof (phaseInterior μ E)) : μ (phaseInterior μ E \ E)=0 := by
  have hzero : (μ.restrict Eᶜ) (phaseInterior μ E)=0 := by
    change (μ.restrict Eᶜ) ((μ.restrict Eᶜ).supportᶜ)=0
    exact Measure.support_mem_ae_of_isLindelof hL
  apply le_antisymm ?_ zero_le
  calc
    μ (phaseInterior μ E \ E)=μ (phaseInterior μ E ∩ Eᶜ) := by rfl
    _ ≤ (μ.restrict Eᶜ) (phaseInterior μ E) := Measure.le_restrict_apply _ _
    _ = 0 := hzero

section HereditarilyLindelof
variable [HereditarilyLindelofSpace X]

theorem phaseInterior_sdiff_null (μ : Measure X) (E : Set X) : μ (phaseInterior μ E \ E)=0 := by
  exact phaseInterior_sdiff_null_of_isLindelof μ E (HereditarilyLindelofSpace.isLindelof _)

theorem phaseOppositeInterior_inter_null (μ : Measure X) (E : Set X) :
    μ (phaseInterior μ Eᶜ ∩ E)=0 := by
  apply measure_mono_null ?_ (phaseInterior_sdiff_null μ Eᶜ)
  intro x hx
  exact ⟨hx.1,fun hxc => hxc hx.2⟩
end HereditarilyLindelof

theorem phaseSupport_congr (μ : Measure X) {E F : Set X} (hEF : E =ᵐ[μ] F) :
    phaseSupport μ E=phaseSupport μ F := by
  change (μ.restrict E).support=(μ.restrict F).support
  rw [Measure.restrict_congr_set hEF]

theorem phaseInterior_congr (μ : Measure X) {E F : Set X} (hEF : E =ᵐ[μ] F) :
    phaseInterior μ E=phaseInterior μ F := by
  unfold phaseInterior
  rw [phaseSupport_congr μ (ae_eq_set_compl_compl.mpr hEF)]

theorem phaseBoundary_congr (μ : Measure X) {E F : Set X} (hEF : E =ᵐ[μ] F) :
    phaseBoundary μ E=phaseBoundary μ F := by
  unfold phaseBoundary
  rw [phaseSupport_congr μ hEF,phaseSupport_congr μ (ae_eq_set_compl_compl.mpr hEF)]

section OpensMeasurable
variable [OpensMeasurableSpace X]

theorem measurableSet_phaseInterior (μ : Measure X) (E : Set X) : MeasurableSet (phaseInterior μ E) :=
  (phaseInterior_isOpen μ E).measurableSet

theorem measurableSet_phaseBoundary (μ : Measure X) (E : Set X) : MeasurableSet (phaseBoundary μ E) :=
  (phaseBoundary_isClosed μ E).measurableSet
end OpensMeasurable
end RicciVerification.EssentialPhase
end

#print axioms RicciVerification.EssentialPhase.phaseSupport
#print axioms RicciVerification.EssentialPhase.phaseInterior
#print axioms RicciVerification.EssentialPhase.phaseBoundary
#print axioms RicciVerification.EssentialPhase.phaseSupport_isClosed
#print axioms RicciVerification.EssentialPhase.phaseInterior_isOpen
#print axioms RicciVerification.EssentialPhase.phaseBoundary_isClosed
#print axioms RicciVerification.EssentialPhase.compl_phaseBoundary
#print axioms RicciVerification.EssentialPhase.phaseSupport_union_compl
#print axioms RicciVerification.EssentialPhase.phaseInteriors_disjoint
#print axioms RicciVerification.EssentialPhase.phaseInteriors_disjoint_of_isOpenPosMeasure
#print axioms RicciVerification.EssentialPhase.phaseInterior_sdiff_null_of_isLindelof
#print axioms RicciVerification.EssentialPhase.phaseInterior_sdiff_null
#print axioms RicciVerification.EssentialPhase.phaseOppositeInterior_inter_null
#print axioms RicciVerification.EssentialPhase.phaseSupport_congr
#print axioms RicciVerification.EssentialPhase.phaseInterior_congr
#print axioms RicciVerification.EssentialPhase.phaseBoundary_congr
#print axioms RicciVerification.EssentialPhase.measurableSet_phaseInterior
#print axioms RicciVerification.EssentialPhase.measurableSet_phaseBoundary
