module

public import RicciVerification.EssentialPhase

/-! Open sets that agree almost everywhere with a phase lie in its essential interior.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream essential-phase and line-chart planning and is
excluded from independent complete-body reviews of this implementation.
The author ran no Lean, SSH, native checks, logs or Comparator.

The support-neighborhood theorem is the pinned Measure support API of
Jon Bannon and Jireh Loreaux. Restriction evaluation is the pinned API of
Johannes Holzl and Mario Carneiro. Their original Apache2 attribution and
the original Mathlib contributors' attribution are retained.

The first lemma only assumes an open set is null for the restricted
opposite-phase measure. The next lemma derives this from mu(U minus E)=0
when U is measurable. The final wrapper obtains that measurability from
OpensMeasurableSpace. E need not be measurable. No full-support,
finite-volume, Lindelof, regularity or sigma-finiteness hypothesis is used.
No boundary-nullity, converse inclusion, propagation or classification is
assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory MeasureTheory.Measure

namespace RicciVerification.PhaseOpenInclusion
noncomputable section
open EssentialPhase
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

theorem open_subset_phaseInterior_of_restrict_null
    (μ : Measure X) (E U : Set X) (hU : IsOpen U)
    (hzero : (μ.restrict Eᶜ) U=0) :
    U⊆phaseInterior μ E := by
  change U⊆(μ.restrict Eᶜ).supportᶜ
  exact Measure.subset_compl_support_of_isOpen hU hzero

theorem open_subset_phaseInterior_of_sdiff_null_of_measurable
    (μ : Measure X) (E U : Set X) (hU : IsOpen U)
    (hUm : MeasurableSet U) (hzero : μ (U\E)=0) :
    U⊆phaseInterior μ E := by
  apply open_subset_phaseInterior_of_restrict_null μ E U hU
  rw [Measure.restrict_apply hUm]
  change μ (U\E)=0
  exact hzero

theorem open_subset_phaseInterior_of_sdiff_null [OpensMeasurableSpace X]
    (μ : Measure X) (E U : Set X) (hU : IsOpen U)
    (hzero : μ (U\E)=0) :
    U⊆phaseInterior μ E :=
  open_subset_phaseInterior_of_sdiff_null_of_measurable
    μ E U hU hU.measurableSet hzero

end
end RicciVerification.PhaseOpenInclusion

#print axioms RicciVerification.PhaseOpenInclusion.open_subset_phaseInterior_of_restrict_null
#print axioms RicciVerification.PhaseOpenInclusion.open_subset_phaseInterior_of_sdiff_null_of_measurable
#print axioms RicciVerification.PhaseOpenInclusion.open_subset_phaseInterior_of_sdiff_null