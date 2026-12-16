module

public import RicciVerification.EssentialPhase
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith

/-!
# AE halfspace classification from an actual essential boundary in a hyperplane

SPDX-License-Identifier: Apache-2.0

Author: Codex AI agent lean_reuse_review. This is one exclusively authorized NEW
unexecuted source draft. The author previously participated in source/reuse
reviews and CK contact/incidence research, and authored the separately credited
transverse, incidence, local-band, planar-band, symplectic-lift, actual-frame and
conjugated-coset drafts. The author is excluded from independent complete-body
review and independent derivation credit for these new bodies. No Lean, native
command, SSH, native log, helper, kernel or Comparator was executed by the author.
Primary elaboration fixes/checks and independent reviews are separate.

The measure mu is an ACTUAL additive Haar measure on a finite-dimensional real
normed Borel space. The set E is measurable. The only geometric hypothesis in
the final classifier is
  EssentialPhase.phaseBoundary mu E subset {x | f x = c}
for the GIVEN nonzero continuous real linear functional f and threshold c.
No phase convexity, AE phase coverage, separator-existence, boundary equality
or hyperplane-nullity premise is supplied.

The level set is first constructed as an ACTUAL AffineSubspace. Its properness
is proved from f != 0, and the pinned canonical addHaar_affineSubspace theorem
then gives its nullity. Thus this argument does not need a submersion theorem.
The actual boundary is null by containment; its complement is exactly the
union of the two actual open essential phases. The owned hereditary-Lindelof
phase-error lemmas then give E equal AE to its actual positive phase.

Both open strict halfspaces of f are proved nonempty and connected. Each lies
in the complement of the actual boundary and hence in the union of two disjoint
open essential phases. IsPreconnected.subset_or_subset puts each WHOLE
halfspace into one of those phases. The four resulting assignments prove,
with the SAME f and c,
  E AE empty OR E AE univ OR E AE {f < c} OR E AE {c < f}.
No equality of the boundary with the whole plane, connectedness of the
complement of a proper subset of a plane, or ordinary-coordinate convexity of
Heisenberg phases is used. Empty/full cases and arbitrary thresholds remain.

Owned EssentialPhase retains its separately credited mathematical_review AI
draft and primary provenance. The generic AE phase-agreement argument below
adapts the actual error/coverage proof in the source_inventory-authored
HeisenbergConvexPhaseClassification to arbitrary X and mu; no classification
or convexity theorem from that module is assumed or imported.

Canonical mathematical reuse and original Apache 2.0 attributions:
* Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar,
  MeasureTheory.Measure.addHaar_affineSubspace:
  Copyright (c) 2021 Floris van Doorn; authors Floris van Doorn, Sebastien Gouezel.
  Inspected source SHA256
  926ea309d9af08631839cb5b8c07efb1f8f64dab2a6f500d227db713a4cd8853.
* Mathlib.Topology.Connected.Basic, IsPreconnected.subset_or_subset:
  Copyright (c) 2017 Johannes Hoelzl; authors Johannes Hoelzl, Mario Carneiro,
  Yury Kudryashov.
* Mathlib.Analysis.Convex.PathConnected, Convex.isConnected:
  Copyright (c) 2020 Patrick Massot; authors Patrick Massot, Yury Kudryashov.
* Mathlib.Analysis.Convex.Basic, convex intervals and linear preimages:
  Copyright (c) 2019 Alexander Bentkamp; authors Alexander Bentkamp,
  Yury Kudryashov, Yael Dillies.
* Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs:
  Copyright (c) 2020 Joseph Myers; author Joseph Myers.
* Mathlib.LinearAlgebra.FiniteDimensional.Basic,
  LinearMap.surjective_of_ne_zero_of_finrank_eq_one:
  Copyright (c) 2019 Chris Hughes; author Chris Hughes.
* Finite-dimensional normed topology retains Sebastien Gouezel's 2019 notice;
  support/restriction/Lindelof reuse retains Jon Bannon, Jireh Loreaux,
  Johannes Hoelzl, Mario Carneiro, Josha Dekker and the original contributors.
All original pinned Lean/Mathlib authorship and license notices remain in their
source files. The exact declaration-matched axiom requests below are for the
primary checker, not a claim of independent transitive/native validation.

This is a generic Euclidean conditional classifier. Obtaining the actual
boundary-plane containment from Heisenberg monotonicity, and transferring
through an actual symmetric-coordinate measure-preserving chart, are separate
applications. No Heisenberg topology/measure instance, CK propagation theorem,
corona theorem or Naor--Young conclusion is asserted here.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure

namespace RicciVerification.EssentialBoundaryHyperplaneClassification
noncomputable section
open EssentialPhase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The actual functional level set is an affine subspace, not a nullity premise. -/
def functionalLevelSubspace (f : X→L[ℝ] ℝ) (c : ℝ) : AffineSubspace ℝ X where
  carrier := {x | f x=c}
  smul_vsub_vadd_mem' := by
    intro t x y z hx hy hz
    change f (t • (x-y)+z)=c
    change f x=c at hx
    change f y=c at hy
    change f z=c at hz
    rw [map_add,map_smul,map_sub,hx,hy,hz,sub_self,smul_zero,zero_add]

theorem functionalLevelSubspace_coe (f : X→L[ℝ] ℝ) (c : ℝ) :
    (functionalLevelSubspace f c : Set X)={x | f x=c} := rfl

theorem functionalLevelSubspace_ne_top (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ) :
    functionalLevelSubspace f c≠⊤ := by
  intro htop
  have h0 : f (0 : X)=c := by
    have hz : (0 : X)∈functionalLevelSubspace f c := by
      rw [htop]
      exact mem_univ _
    exact hz
  have hc : c=0 := by simpa only [map_zero] using h0.symm
  apply hf
  apply ContinuousLinearMap.ext
  intro x
  change f x=0
  have hx : x∈functionalLevelSubspace f c := by
    rw [htop]
    exact mem_univ _
  change f x=c at hx
  exact hx.trans hc

/-- Canonical Haar nullity of a proved proper actual affine subspace. -/
theorem functionalLevel_null (μ : Measure X) [IsAddHaarMeasure μ]
    (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ) :
    μ {x : X | f x=c}=0 := by
  change μ (functionalLevelSubspace f c : Set X)=0
  exact addHaar_affineSubspace μ (functionalLevelSubspace f c)
    (functionalLevelSubspace_ne_top f hf c)

/-- A nonzero real functional is actually onto; no nonempty-halfspace premise. -/
theorem nonzeroFunctional_surjective (f : X→L[ℝ] ℝ) (hf : f≠0) :
    Function.Surjective f := by
  classical
  have hex : ∃x : X,f x≠0 := by
    by_contra hn
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    change f x=(0 : ℝ)
    by_contra hx
    exact hn ⟨x,hx⟩
  obtain ⟨x,hx⟩ := hex
  intro y
  refine ⟨(y/f x) • x,?_⟩
  rw [map_smul,smul_eq_mul]
  exact div_mul_cancel₀ y hx

theorem strict_halfspaces_connected (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ) :
    IsConnected {x : X | f x<c} ∧ IsConnected {x : X | c<f x} := by
  have hsurj := nonzeroFunctional_surjective f hf
  obtain ⟨x,hx⟩ := hsurj (c-1)
  obtain ⟨y,hy⟩ := hsurj (c+1)
  have hbelow : ({x : X | f x<c} : Set X).Nonempty := by
    refine ⟨x,?_⟩
    change f x<c
    rw [hx]
    linarith
  have habove : ({x : X | c<f x} : Set X).Nonempty := by
    refine ⟨y,?_⟩
    change c<f y
    rw [hy]
    linarith
  have hbelowConvex : Convex ℝ {x : X | f x<c} :=
    (convex_Iio c).linear_preimage f.toLinearMap
  have haboveConvex : Convex ℝ {x : X | c<f x} :=
    (convex_Ioi c).linear_preimage f.toLinearMap
  exact ⟨hbelowConvex.isConnected hbelow,haboveConvex.isConnected habove⟩

/-- Pointwise phase coverage OFF the given plane follows from the ACTUAL
boundary definition and containment, with no AE-coverage premise. -/
theorem outside_level_subset_phase_union (μ : Measure X) (E : Set X)
    (f : X→L[ℝ] ℝ) (c : ℝ)
    (hboundary : phaseBoundary μ E⊆{x : X | f x=c}) :
    {x : X | f x≠c}⊆phaseInterior μ E ∪ phaseInterior μ Eᶜ := by
  intro x hx
  have hxcompl : x∈(phaseBoundary μ E)ᶜ := by
    intro hxboundary
    exact hx (hboundary hxboundary)
  rwa [compl_phaseBoundary μ E] at hxcompl

theorem phaseBoundary_null_of_subset_level (μ : Measure X) [IsAddHaarMeasure μ]
    (E : Set X) (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ)
    (hboundary : phaseBoundary μ E⊆{x : X | f x=c}) :
    μ (phaseBoundary μ E)=0 :=
  measure_mono_null hboundary (functionalLevel_null μ f hf c)

theorem ae_phase_cover_of_boundary_subset_level
    (μ : Measure X) [IsAddHaarMeasure μ]
    (E : Set X) (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ)
    (hboundary : phaseBoundary μ E⊆{x : X | f x=c}) :
    ∀ᵐ x : X ∂μ,x∈phaseInterior μ E ∪ phaseInterior μ Eᶜ := by
  have hnot : ∀ᵐ x : X ∂μ,x∉phaseBoundary μ E :=
    measure_eq_zero_iff_ae_notMem.mp
      (phaseBoundary_null_of_subset_level μ E f hf c hboundary)
  filter_upwards [hnot] with x hx
  have hxcompl : x∈(phaseBoundary μ E)ᶜ := hx
  rwa [compl_phaseBoundary μ E] at hxcompl

/-- Generic form of the owned actual phase-error argument. Neither a finite
measure nor pointwise agreement with E is assumed. -/
theorem ae_phase_agreement (μ : Measure X) (E : Set X) :
    ∀ᵐ x : X ∂μ,
      (x∈phaseInterior μ E → x∈E) ∧
      (x∈phaseInterior μ Eᶜ → x∉E) := by
  classical
  have hOne : ∀ᵐ x : X ∂μ,x∉phaseInterior μ E \ E :=
    measure_eq_zero_iff_ae_notMem.mp (phaseInterior_sdiff_null μ E)
  have hZero : ∀ᵐ x : X ∂μ,x∉phaseInterior μ Eᶜ ∩ E :=
    measure_eq_zero_iff_ae_notMem.mp (phaseOppositeInterior_inter_null μ E)
  filter_upwards [hOne,hZero] with x hxOne hxZero
  constructor
  · intro hx
    by_contra hxE
    exact hxOne ⟨hx,hxE⟩
  · intro hx hxE
    exact hxZero ⟨hx,hxE⟩

theorem ae_eq_phaseInterior_of_boundary_subset_level
    (μ : Measure X) [IsAddHaarMeasure μ]
    (E : Set X) (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ)
    (hboundary : phaseBoundary μ E⊆{x : X | f x=c}) :
    E =ᵐ[μ] phaseInterior μ E := by
  filter_upwards [ae_phase_cover_of_boundary_subset_level μ E f hf c hboundary,
    ae_phase_agreement μ E] with x hxCover hxAgree
  constructor
  · intro hxE
    rcases hxCover with hxOne | hxZero
    · exact hxOne
    · exact False.elim (hxAgree.2 hxZero hxE)
  · exact hxAgree.1

/-- Each WHOLE strict halfspace is in one of the two actual open essential
phases. Their convexity is not a hypothesis. -/
theorem strict_halfspaces_each_in_one_phase
    (μ : Measure X) [IsAddHaarMeasure μ]
    (E : Set X) (hE : MeasurableSet E)
    (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ)
    (hboundary : phaseBoundary μ E⊆{x : X | f x=c}) :
    (({x : X | f x<c}⊆phaseInterior μ E) ∨
      ({x : X | f x<c}⊆phaseInterior μ Eᶜ)) ∧
    (({x : X | c<f x}⊆phaseInterior μ E) ∨
      ({x : X | c<f x}⊆phaseInterior μ Eᶜ)) := by
  have hconnected := strict_halfspaces_connected f hf c
  have hdisjoint : Disjoint (phaseInterior μ E) (phaseInterior μ Eᶜ) :=
    phaseInteriors_disjoint_of_isOpenPosMeasure μ E hE
  have hbelowCover : {x : X | f x<c}⊆phaseInterior μ E ∪ phaseInterior μ Eᶜ := by
    intro x hx
    exact outside_level_subset_phase_union μ E f c hboundary (ne_of_lt hx)
  have haboveCover : {x : X | c<f x}⊆phaseInterior μ E ∪ phaseInterior μ Eᶜ := by
    intro x hx
    exact outside_level_subset_phase_union μ E f c hboundary (ne_of_gt hx)
  exact ⟨IsPreconnected.subset_or_subset (phaseInterior_isOpen μ E)
      (phaseInterior_isOpen μ Eᶜ) hdisjoint hbelowCover hconnected.1.isPreconnected,
    IsPreconnected.subset_or_subset (phaseInterior_isOpen μ E)
      (phaseInterior_isOpen μ Eᶜ) hdisjoint haboveCover hconnected.2.isPreconnected⟩

/-- Final AE classification from ONLY measurability, actual Haar structure and
containment of the ACTUAL phaseBoundary in the GIVEN nonzero functional plane.
The SAME f and c occur in both possible halfspace conclusions. -/
theorem ae_empty_univ_or_strict_halfspace_of_phaseBoundary_subset
    (μ : Measure X) [IsAddHaarMeasure μ]
    (E : Set X) (hE : MeasurableSet E)
    (f : X→L[ℝ] ℝ) (hf : f≠0) (c : ℝ)
    (hboundary : phaseBoundary μ E⊆{x : X | f x=c}) :
    E =ᵐ[μ] (∅ : Set X) ∨ E =ᵐ[μ] (univ : Set X) ∨
      E =ᵐ[μ] {x : X | f x<c} ∨ E =ᵐ[μ] {x : X | c<f x} := by
  classical
  have hEq : E =ᵐ[μ] phaseInterior μ E :=
    ae_eq_phaseInterior_of_boundary_subset_level μ E f hf c hboundary
  have hnotPlane : ∀ᵐ x : X ∂μ,f x≠c :=
    measure_eq_zero_iff_ae_notMem.mp (functionalLevel_null μ f hf c)
  have hdisjoint : Disjoint (phaseInterior μ E) (phaseInterior μ Eᶜ) :=
    phaseInteriors_disjoint_of_isOpenPosMeasure μ E hE
  have hno : ∀x : X,x∈phaseInterior μ E → x∈phaseInterior μ Eᶜ → False :=
    fun _ hx hy => Set.disjoint_left.mp hdisjoint hx hy
  obtain ⟨hbelow,habove⟩ :=
    strict_halfspaces_each_in_one_phase μ E hE f hf c hboundary
  rcases hbelow with hbelowOne | hbelowZero
  · rcases habove with haboveOne | haboveZero
    · right
      left
      filter_upwards [hEq,hnotPlane] with x hxEq hxNot
      constructor
      · intro _
        exact mem_univ x
      · intro _
        rcases lt_or_gt_of_ne hxNot with hxBelow | hxAbove
        · exact hxEq.mpr (hbelowOne hxBelow)
        · exact hxEq.mpr (haboveOne hxAbove)
    · right
      right
      left
      filter_upwards [hEq,hnotPlane] with x hxEq hxNot
      constructor
      · intro hxE
        rcases lt_or_gt_of_ne hxNot with hxBelow | hxAbove
        · exact hxBelow
        · exact False.elim (hno x (hxEq.mp hxE) (haboveZero hxAbove))
      · intro hxBelow
        exact hxEq.mpr (hbelowOne hxBelow)
  · rcases habove with haboveOne | haboveZero
    · right
      right
      right
      filter_upwards [hEq,hnotPlane] with x hxEq hxNot
      constructor
      · intro hxE
        rcases lt_or_gt_of_ne hxNot with hxBelow | hxAbove
        · exact False.elim (hno x (hxEq.mp hxE) (hbelowZero hxBelow))
        · exact hxAbove
      · intro hxAbove
        exact hxEq.mpr (haboveOne hxAbove)
    · left
      filter_upwards [hEq,hnotPlane] with x hxEq hxNot
      constructor
      · intro hxE
        have hxZero : x∈phaseInterior μ Eᶜ := by
          rcases lt_or_gt_of_ne hxNot with hxBelow | hxAbove
          · exact hbelowZero hxBelow
          · exact haboveZero hxAbove
        exact False.elim (hno x (hxEq.mp hxE) hxZero)
      · intro hxEmpty
        exact False.elim hxEmpty

end
end RicciVerification.EssentialBoundaryHyperplaneClassification
end

#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.functionalLevelSubspace
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.functionalLevelSubspace_coe
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.functionalLevelSubspace_ne_top
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.functionalLevel_null
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.nonzeroFunctional_surjective
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.strict_halfspaces_connected
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.outside_level_subset_phase_union
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.phaseBoundary_null_of_subset_level
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.ae_phase_cover_of_boundary_subset_level
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.ae_phase_agreement
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.ae_eq_phaseInterior_of_boundary_subset_level
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.strict_halfspaces_each_in_one_phase
#print axioms RicciVerification.EssentialBoundaryHyperplaneClassification.ae_empty_univ_or_strict_halfspace_of_phaseBoundary_subset

