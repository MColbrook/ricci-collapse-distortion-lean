module

public import RicciVerification.RealAENoAlternation
public import RicciVerification.OpenConvexPhaseSeparation
public import RicciVerification.HeisenbergCoordinateMeasure
public import TauCeti.MeasureTheory.Measure.Lebesgue.EssentialConvexity
public import TauCeti.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Actual AE ordinary-line monotonicity implies an AE affine halfspace

SPDX-License-Identifier: Apache-2.0

Author: Codex AI agent lean_reuse_review. This is one exclusively authorized NEW
unexecuted source draft. The author previously participated in source/reuse
reviews and CK contact/incidence research and authored separately credited
transverse, incidence, local-band, planar-band, symplectic-lift, actual-frame,
conjugated-coset and essential-boundary classifier drafts. The author is excluded
from independent complete-body review and independent derivation credit for
these new bodies. No Lean, native command, SSH, native log, helper, kernel or
Comparator was executed by this author. Primary checks/fixes and independent
reviews are separate.

The final input is the ACTUAL product-norm CoordinateSpace 2, with its unchanged
ordinary coordinate product volume. F is measurable, and for EVERY fixed
ordinary direction W, ALMOST EVERY ordinary base point q has
  AENoAlternation {t | q + t smul W in F}.
There is no common exceptional set over all directions, no convexity or phase
coverage premise, and no finite-volume/global-L1 premise.

A genuine ContinuousLinearEquiv.ofFinrankEq maps this source to the separate
EuclideanSpace Real (Fin 5). The source norm is not replaced by an inner-product
norm. Both directions of this actual CLE are nonsingular for their actual Haar
volumes by ContinuousAddEquiv.quasiMeasurePreserving_addHaar. Only linearity and
these two measure-class statements are used; no Jacobian normalization or
isometry assertion is required.

In the Euclidean target, fix a unit e BEFORE pulling an AE-basepoint statement
through the actual measure-preserving orthogonalLineEquiv. The FORWARD
ae_ae_of_ae_prod theorem gives AE orthogonal offsets y with AE good anchoring
times a. A good ACTUAL a is selected, and the interval representative of the
line based at y+a*e is pulled back by t |-> t-a. Translation measure preservation
and OrdConnected.preimage_mono pay this reanchoring. The proof never evaluates
an AE anchoring-time assertion at 0 or restricts an ambient AE set to e-perp.

The pinned EssentialConvexity theorem gives a convex representative K of F,
and separately L of its complement. Its representative is the density-one
point set; it is not assumed open or closed. Canonical convex-frontier nullity
gives F AE interior K and complement F AE interior L, INCLUDING empty interiors,
lower-dimensional sets and unbounded/infinite-volume sets. These two open convex
sets have an AE-empty intersection, hence an ACTUALLY empty intersection by
positive measure on nonempty open sets. Their AE-full union is dense. Empty
interior cases give AE empty/full; otherwise the separately proved exact
open-convex geometric separation constructs a nonzero continuous functional.
Thus convexity, coverage and separation are all derived rather than supplied.

Canonical reuse is from the ACTUAL pinned TauCeti
c7c4564a2d2b8569c6b0b754ab2de02515355909 and Mathlib
a7bad5ae42e320dcf36ebf887120108d5239c727 sources:
* TauCeti/MeasureTheory/Measure/Lebesgue/EssentialConvexity.lean,
  TauCeti.exists_convex_ae_eq_of_ae_lineSection_ordConnected, SHA256
  92ec4dda4a251fef5a82dc28965f80042cc4990e2564e716a60ccbe4401f0ea9;
* TauCeti/MeasureTheory/Measure/Lebesgue/OrthogonalSlices.lean,
  TauCeti.measurePreserving_orthogonalLineEquiv, SHA256
  0b6245c600f7311716ebe03536597efdd470801cf098d31c4f115c1e09cd937a;
* TauCeti/MeasureTheory/Measure/Haar/Unique.lean,
  ContinuousAddEquiv.quasiMeasurePreserving_addHaar, SHA256
  b2ae74123e1141ba45ba4d9a236b5ff48a65615997f0eab21aad74eeae20f632.
Each actual Tau Ceti header is Copyright (c) 2026 The Tau Ceti contributors,
Released under Apache 2.0 license, Authors: The Tau Ceti contributors.
The essential-convexity proof compares missing volumes of line cylinders and
uses density points; no unproved convolution/classification theorem is inserted.

Mathlib.Analysis.Convex.Measure, Convex.addHaar_frontier, retains Yury
Kudryashov's 2022 Apache 2.0 notice; Borel AE interior equality retains the original
Mathlib contributors. Product/Fubini/translation/QMP APIs retain Floris van
Doorn, Johannes Hoelzl, Mario Carneiro and their original contributors.
Finite-dimensional CLEs retain Sebastien Gouezel and Anatole Dedecker's
attribution, and PiL2/orthogonal-coordinate interfaces retain their original
pinned notices. Owned RealAENoAlternation and OpenConvexPhaseSeparation retain
source_inventory's separately credited AI drafts and primary fixes; the latter
retains Bhavik Mehta/Yael Dillies and Alexander Bentkamp/Yury Kudryashov's
geometric separation attribution. HeisenbergCoordinateMeasure retains its
mathematical_review draft/primary provenance. All original licenses/notices
remain in their source files.

This module does not derive the ordinary-line premise from horizontal Heisenberg
defects, choose one exceptional-set complement for uncountably many directions,
or assert a raw-coordinate halfspace. Applying the final theorem to the actual
symmetric-coordinate image and pulling back through that actual MP chart is a
separate assembly. No Naor--Young/corona conclusion is asserted. The exact axiom
requests below are for the primary checker, not an independent transitive audit.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology RealInnerProductSpace

namespace RicciVerification.EuclideanAELineClassification
noncomputable section
open RealAENoAlternation OpenConvexPhaseSeparation HeisenbergCoordinateMeasure
attribute [local instance] Classical.propDecidable

/-- The ACTUAL ordinary affine line, independent of any Heisenberg flow. -/
def ordinaryLineCut {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (v x : X) : Set ℝ := {t | x+t • v∈S}

theorem ordinaryLineCut_compl {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (v x : X) :
    ordinaryLineCut Sᶜ v x=(ordinaryLineCut S v x)ᶜ := rfl

theorem ordinaryLineCut_linear_preimage
    {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (L : X→ₗ[ℝ] Y) (S : Set Y) (v x : X) :
    ordinaryLineCut (L ⁻¹' S) v x=ordinaryLineCut S (L v) (L x) := by
  ext t
  simp only [ordinaryLineCut,Set.mem_setOf_eq,Set.mem_preimage,map_add,map_smul]

theorem measurableSet_ordinaryLineCut
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Set X) (hS : MeasurableSet S) (v x : X) :
    MeasurableSet (ordinaryLineCut S v x) := by
  have hline : Continuous (fun t : ℝ => x+t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hS.preimage hline.measurable

theorem exists_ordConnected_ae_eq_of_noAlternation
    (T : Set ℝ) (hT : MeasurableSet T) (hno : AENoAlternation T) :
    ∃I : Set ℝ,OrdConnected I ∧ T =ᵐ[volume] I := by
  rcases ae_empty_univ_or_open_ray T hT hno with hEmpty | hUniv | ⟨c,hLower | hUpper⟩
  · exact ⟨∅,inferInstance,hEmpty⟩
  · exact ⟨univ,inferInstance,hUniv⟩
  · exact ⟨Iio c,inferInstance,hLower⟩
  · exact ⟨Ioi c,inferInstance,hUpper⟩

/-- Reanchor from the chosen actual good time a; no assertion at a fixed AE time. -/
theorem ordinaryLineCut_reanchor {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (v x : X) (a : ℝ) :
    ordinaryLineCut S v x=
      (fun t : ℝ => t-a) ⁻¹' ordinaryLineCut S v (x+a • v) := by
  ext t
  have hpoint : (x+a • v)+(t-a) • v=x+t • v := by
    rw [sub_smul]
    abel
  simp only [ordinaryLineCut,Set.mem_setOf_eq,Set.mem_preimage,hpoint]

theorem ordConnected_representative_reanchor
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (v x : X) (a : ℝ) (I : Set ℝ) (hI : OrdConnected I)
    (hEq : ordinaryLineCut S v (x+a • v) =ᵐ[volume] I) :
    ∃J : Set ℝ,OrdConnected J ∧ ordinaryLineCut S v x =ᵐ[volume] J := by
  have hshift : MeasurePreserving (fun t : ℝ => t-a) volume volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-a))
  refine ⟨(fun t : ℝ => t-a) ⁻¹' I,
    hI.preimage_mono (fun _ _ h => sub_le_sub_right h a),?_⟩
  rw [ordinaryLineCut_reanchor S v x a]
  exact hshift.quasiMeasurePreserving.preimage_ae_eq hEq

section InnerProduct

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem all_ae_noAlternation_compl (S : Set X)
    (h : ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut S v x)) :
    ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut Sᶜ v x) := by
  intro v
  filter_upwards [h v] with x hx
  rw [ordinaryLineCut_compl]
  exact aeNoAlternation_compl hx

theorem ae_ordConnected_ordinaryLineCut (S : Set X) (hS : MeasurableSet S)
    (h : ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut S v x))
    (v : X) :
    ∀ᵐ x : X ∂volume,∃I : Set ℝ,OrdConnected I ∧
      ordinaryLineCut S v x =ᵐ[volume] I := by
  filter_upwards [h v] with x hx
  exact exists_ordConnected_ae_eq_of_noAlternation (ordinaryLineCut S v x)
    (measurableSet_ordinaryLineCut S hS v x) hx

/-- The fixed-e ambient AE statement is pulled through the genuine orthogonal
product coordinates, then only FORWARD Fubini is used. Each AE offset supplies
a good ACTUAL anchoring time, which is paid by real reanchoring above. -/
theorem ae_orthogonal_lineSection_ordConnected
    (S : Set X) (hS : MeasurableSet S)
    (h : ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut S v x))
    (e : X) (he : ‖e‖=1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,∃I : Set ℝ,OrdConnected I ∧
      {t : ℝ | (y : X)+t • e∈S} =ᵐ[volume] I := by
  have hp : ∀ᵐ z : (ℝ ∙ e)ᗮ×ℝ ∂(volume.prod volume),
      ∃I : Set ℝ,OrdConnected I ∧
        ordinaryLineCut S e (TauCeti.orthogonalLineEquiv e he z) =ᵐ[volume] I :=
    (TauCeti.measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving.ae
      (ae_ordConnected_ordinaryLineCut S hS h e)
  have hrows := Measure.ae_ae_of_ae_prod hp
  filter_upwards [hrows] with y hy
  obtain ⟨a,I,hI,hEq⟩ := hy.exists
  have hEq' : ordinaryLineCut S e ((y : X)+a • e) =ᵐ[volume] I := by
    simpa only [TauCeti.orthogonalLineEquiv_apply] using hEq
  exact ordConnected_representative_reanchor S e (y : X) a I hI hEq'

/-- The convex representative is DERIVED by the pinned density-cylinder theorem. -/
theorem exists_convex_ae_eq_of_all_ae_noAlternation
    (S : Set X) (hS : MeasurableSet S)
    (h : ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut S v x)) :
    ∃K : Set X,Convex ℝ K ∧ S =ᵐ[volume] K :=
  TauCeti.exists_convex_ae_eq_of_ae_lineSection_ordConnected hS.nullMeasurableSet
    (fun e he => ae_orthogonal_lineSection_ordConnected S hS h e he)

/-- Actual open convex AE representatives of BOTH phases, with their actual
disjointness and dense union derived. Neither representative needs finite volume. -/
theorem exists_open_convex_ae_partition
    (S : Set X) (hS : MeasurableSet S)
    (h : ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut S v x)) :
    ∃U V : Set X,IsOpen U ∧ IsOpen V ∧ Convex ℝ U ∧ Convex ℝ V ∧
      S =ᵐ[volume] U ∧ Sᶜ =ᵐ[volume] V ∧ Disjoint U V ∧ Dense (U∪V) := by
  obtain ⟨K,hK,hSK⟩ := exists_convex_ae_eq_of_all_ae_noAlternation S hS h
  obtain ⟨L,hL,hScL⟩ := exists_convex_ae_eq_of_all_ae_noAlternation Sᶜ hS.compl
    (all_ae_noAlternation_compl S h)
  let U : Set X := interior K
  let V : Set X := interior L
  have hUo : IsOpen U := isOpen_interior
  have hVo : IsOpen V := isOpen_interior
  have hUc : Convex ℝ U := hK.interior
  have hVc : Convex ℝ V := hL.interior
  have hSU : S =ᵐ[volume] U :=
    hSK.trans (interior_ae_eq_of_null_frontier (hK.addHaar_frontier volume)).symm
  have hScV : Sᶜ =ᵐ[volume] V :=
    hScL.trans (interior_ae_eq_of_null_frontier (hL.addHaar_frontier volume)).symm
  have hUVae : U∩V =ᵐ[volume] (∅ : Set X) := by
    filter_upwards [hSU,hScV] with x hxU hxV
    constructor
    · intro hx
      exact False.elim ((hxV.mpr hx.2) (hxU.mpr hx.1))
    · intro hx
      exact False.elim hx
  have hUVempty : U∩V=∅ :=
    (IsOpen.ae_eq_empty_iff_eq (μ:=(volume : Measure X)) (hUo.inter hVo)).mp hUVae
  have hdisjoint : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr hUVempty
  have hcover : ∀ᵐ x : X ∂volume,x∈U∪V := by
    filter_upwards [hSU,hScV] with x hxU hxV
    by_cases hx : x∈S
    · exact Or.inl (hxU.mp hx)
    · exact Or.inr (hxV.mp hx)
  have hdense : Dense (U∪V) := Measure.dense_of_ae (μ:=(volume : Measure X)) hcover
  exact ⟨U,V,hUo,hVo,hUc,hVc,hSU,hScV,hdisjoint,hdense⟩

theorem ae_empty_univ_or_halfspace_of_all_ae_noAlternation
    (S : Set X) (hS : MeasurableSet S)
    (h : ∀v : X,∀ᵐ x : X ∂volume,AENoAlternation (ordinaryLineCut S v x)) :
    S =ᵐ[volume] (∅ : Set X) ∨ S =ᵐ[volume] (univ : Set X) ∨
      ∃(f : X→L[ℝ] ℝ)(c : ℝ),f≠0 ∧ S =ᵐ[volume] {x : X | c<f x} := by
  obtain ⟨U,V,hUo,hVo,hUc,hVc,hSU,hScV,hdisjoint,hdense⟩ :=
    exists_open_convex_ae_partition S hS h
  by_cases hUn : U.Nonempty
  · by_cases hVn : V.Nonempty
    · right
      right
      have hdenseVU : Dense (V∪U) := by simpa only [Set.union_comm] using hdense
      obtain ⟨f,c,hf,_hVeq,hUeq⟩ := exists_nonzero_dual_exact_halfspaces
        V U hVo hUo hVc hUc hVn hUn hdisjoint.symm hdenseVU
      exact ⟨f,c,hf,by simpa only [hUeq] using hSU⟩
    · right
      left
      have hVempty : V=∅ := Set.not_nonempty_iff_eq_empty.mp hVn
      filter_upwards [hScV] with x hxV
      constructor
      · intro _
        exact mem_univ x
      · intro _
        by_contra hxS
        have hx : x∈V := hxV.mp hxS
        rw [hVempty] at hx
        exact hx
  · left
    have hUempty : U=∅ := Set.not_nonempty_iff_eq_empty.mp hUn
    simpa only [hUempty] using hSU

end InnerProduct

/-- A genuine CLE between DIFFERENT normed spaces. The source product norm is
unchanged; only its proved real dimension five is used. -/
def coordinateEuclideanEquiv :
    CoordinateSpace 2 ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    norm_num [CoordinateSpace,HorizontalSpace,CoordinateVector,
      Module.finrank_prod,Module.finrank_pi,finrank_euclideanSpace])

/-- Canonical actual product Haar measure, installed locally by subsequent proofs. -/
theorem coordinateVolume_isAddHaarMeasure (m : ℕ) :
    IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m)) (volume : Measure (CoordinateVector m))
  exact Measure.prod.instIsAddHaarMeasure
    (volume : Measure (HorizontalSpace m)) (volume : Measure ℝ)

theorem coordinateEuclideanEquiv_quasiMeasurePreserving :
    QuasiMeasurePreserving coordinateEuclideanEquiv
      (volume : Measure (CoordinateSpace 2))
      (volume : Measure (EuclideanSpace ℝ (Fin 5))) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace 2)) :=
    coordinateVolume_isAddHaarMeasure 2
  exact coordinateEuclideanEquiv.toContinuousAddEquiv.quasiMeasurePreserving_addHaar
    (volume : Measure (CoordinateSpace 2))
    (volume : Measure (EuclideanSpace ℝ (Fin 5)))

theorem coordinateEuclideanEquiv_symm_quasiMeasurePreserving :
    QuasiMeasurePreserving coordinateEuclideanEquiv.symm
      (volume : Measure (EuclideanSpace ℝ (Fin 5)))
      (volume : Measure (CoordinateSpace 2)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace 2)) :=
    coordinateVolume_isAddHaarMeasure 2
  exact coordinateEuclideanEquiv.symm.toContinuousAddEquiv.quasiMeasurePreserving_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 5)))
    (volume : Measure (CoordinateSpace 2))

/-- The image cut, written using the genuine global inverse. -/
def euclideanCut (F : Set (CoordinateSpace 2)) : Set (EuclideanSpace ℝ (Fin 5)) :=
  coordinateEuclideanEquiv.symm ⁻¹' F

theorem measurableSet_euclideanCut (F : Set (CoordinateSpace 2)) (hF : MeasurableSet F) :
    MeasurableSet (euclideanCut F) :=
  hF.preimage coordinateEuclideanEquiv.symm.continuous.measurable

theorem ordinaryLineCut_euclideanCut (F : Set (CoordinateSpace 2))
    (v x : EuclideanSpace ℝ (Fin 5)) :
    ordinaryLineCut (euclideanCut F) v x=
      ordinaryLineCut F (coordinateEuclideanEquiv.symm v) (coordinateEuclideanEquiv.symm x) := by
  ext t
  simp only [ordinaryLineCut,euclideanCut,Set.mem_setOf_eq,Set.mem_preimage,map_add,map_smul]

/-- Fix v before transporting its AE-basepoint statement through the actual inverse. -/
theorem all_ae_noAlternation_euclideanCut
    (F : Set (CoordinateSpace 2))
    (h : ∀W : CoordinateSpace 2,∀ᵐ q : CoordinateSpace 2 ∂volume,
      AENoAlternation (ordinaryLineCut F W q)) :
    ∀v : EuclideanSpace ℝ (Fin 5),∀ᵐ x : EuclideanSpace ℝ (Fin 5) ∂volume,
      AENoAlternation (ordinaryLineCut (euclideanCut F) v x) := by
  intro v
  have hp := coordinateEuclideanEquiv_symm_quasiMeasurePreserving.ae
    (h (coordinateEuclideanEquiv.symm v))
  filter_upwards [hp] with x hx
  rw [ordinaryLineCut_euclideanCut]
  exact hx

theorem coordinate_preimage_euclideanCut (F : Set (CoordinateSpace 2)) :
    coordinateEuclideanEquiv ⁻¹' euclideanCut F=F := by
  ext q
  simp only [euclideanCut,Set.mem_preimage,coordinateEuclideanEquiv.symm_apply_apply]

/-- Final intended Source interface. The actual ordinary product-coordinate
set is measurable and has AE nonalternating lines in EACH fixed direction.
Everything else, including both convex representatives, is derived. -/
theorem coordinate_ae_empty_univ_or_halfspace
    (F : Set (CoordinateSpace 2)) (hF : MeasurableSet F)
    (h : ∀W : CoordinateSpace 2,∀ᵐ q : CoordinateSpace 2 ∂volume,
      AENoAlternation (ordinaryLineCut F W q)) :
    F =ᵐ[volume] (∅ : Set (CoordinateSpace 2)) ∨
      F =ᵐ[volume] (univ : Set (CoordinateSpace 2)) ∨
      ∃(f : CoordinateSpace 2→L[ℝ] ℝ)(c : ℝ),f≠0 ∧
        F =ᵐ[volume] {q : CoordinateSpace 2 | c<f q} := by
  have hEuclidean := ae_empty_univ_or_halfspace_of_all_ae_noAlternation
    (euclideanCut F) (measurableSet_euclideanCut F hF)
    (all_ae_noAlternation_euclideanCut F h)
  rcases hEuclidean with hEmpty | hUniv | hHalfspace
  · left
    have hp := coordinateEuclideanEquiv_quasiMeasurePreserving.preimage_ae_eq hEmpty
    simpa only [coordinate_preimage_euclideanCut,Set.preimage_empty] using hp
  · right
    left
    have hp := coordinateEuclideanEquiv_quasiMeasurePreserving.preimage_ae_eq hUniv
    simpa only [coordinate_preimage_euclideanCut,Set.preimage_univ] using hp
  · right
    right
    obtain ⟨f,c,hf,hHalfspace⟩ := hHalfspace
    let g : CoordinateSpace 2→L[ℝ] ℝ :=
      f.comp coordinateEuclideanEquiv.toContinuousLinearMap
    refine ⟨g,c,?_,?_⟩
    · intro hg
      apply hf
      apply ContinuousLinearMap.ext
      intro y
      obtain ⟨q,rfl⟩ := coordinateEuclideanEquiv.surjective y
      have hq := congrArg (fun k : CoordinateSpace 2→L[ℝ] ℝ => k q) hg
      exact hq
    · have hp := coordinateEuclideanEquiv_quasiMeasurePreserving.preimage_ae_eq hHalfspace
      rw [coordinate_preimage_euclideanCut] at hp
      change F =ᵐ[volume] {q : CoordinateSpace 2 | c<f (coordinateEuclideanEquiv q)}
      exact hp

end
end RicciVerification.EuclideanAELineClassification
end

#print axioms RicciVerification.EuclideanAELineClassification.ordinaryLineCut
#print axioms RicciVerification.EuclideanAELineClassification.ordinaryLineCut_compl
#print axioms RicciVerification.EuclideanAELineClassification.ordinaryLineCut_linear_preimage
#print axioms RicciVerification.EuclideanAELineClassification.measurableSet_ordinaryLineCut
#print axioms RicciVerification.EuclideanAELineClassification.exists_ordConnected_ae_eq_of_noAlternation
#print axioms RicciVerification.EuclideanAELineClassification.ordinaryLineCut_reanchor
#print axioms RicciVerification.EuclideanAELineClassification.ordConnected_representative_reanchor
#print axioms RicciVerification.EuclideanAELineClassification.all_ae_noAlternation_compl
#print axioms RicciVerification.EuclideanAELineClassification.ae_ordConnected_ordinaryLineCut
#print axioms RicciVerification.EuclideanAELineClassification.ae_orthogonal_lineSection_ordConnected
#print axioms RicciVerification.EuclideanAELineClassification.exists_convex_ae_eq_of_all_ae_noAlternation
#print axioms RicciVerification.EuclideanAELineClassification.exists_open_convex_ae_partition
#print axioms RicciVerification.EuclideanAELineClassification.ae_empty_univ_or_halfspace_of_all_ae_noAlternation
#print axioms RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv
#print axioms RicciVerification.EuclideanAELineClassification.coordinateVolume_isAddHaarMeasure
#print axioms RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv_quasiMeasurePreserving
#print axioms RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv_symm_quasiMeasurePreserving
#print axioms RicciVerification.EuclideanAELineClassification.euclideanCut
#print axioms RicciVerification.EuclideanAELineClassification.measurableSet_euclideanCut
#print axioms RicciVerification.EuclideanAELineClassification.ordinaryLineCut_euclideanCut
#print axioms RicciVerification.EuclideanAELineClassification.all_ae_noAlternation_euclideanCut
#print axioms RicciVerification.EuclideanAELineClassification.coordinate_preimage_euclideanCut
#print axioms RicciVerification.EuclideanAELineClassification.coordinate_ae_empty_univ_or_halfspace

