module

public import RicciVerification.H3TwoLegNullTransfer
public import RicciVerification.H3TwoLegXChart
public import RicciVerification.PhaseOpenInclusion
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

/-! A bounded actual two-leg chart propagation step for H3 essential phases.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. Its mathematical_review author drafted the
upstream Y-coordinate chart, null-transfer and phase-open interfaces, and
participated in the corrected CK/NY proof planning. The author is excluded
from independent complete-body reviews of this implementation and ran no
Lean, SSH, native checks, logs or Comparator.

The actual two-leg endpoint is p*exp(v)*exp(w), in the owned nonsymmetric
Heisenberg product, at EVERY fixed p. The ordinary product-coordinate
parameter space Legs and the marked endpoint target have real dimension
four. Only the explicit rebracketing markedRebracket is used to apply the
canonical SAME-SPACE differentiable null-image theorem. No unjustified
different-space application, determinant identity, measure preservation
of the polynomial endpoint map, or global Lipschitz bound is assumed.

The generic rectangle lemma proves that if the endpoint error on B is
four-dimensionally null and N times a nonempty open real interval lies
in the actual augmented image of B, then N minus E is three-dimensionally
null. E, N, B and their errors need not be measurable for this null-set
argument. Product rectangles are evaluated by the actual product measure;
the positive interval factor is derived, not supplied as a volume bound.

The topological supplier CONSTRUCTS the needed open N and positive-width
interval from the genuine patch homeomorphism and B open. The final Y-
and X-patch wrappers therefore assume only B open, q in B and the actual
patch, and null endpoint error on B. They conclude essential phase
membership at the actual endpoint of q. The final wrapper covers every
nonzero total horizontal displacement using the two owned actual charts.
No nonzero-x or nonzero-y conclusion is claimed at zero displacement.

This is propagation ONLY from an OPEN PARAMETER REGION whose endpoint
values agree almost everywhere with E. It does not construct such a
region from good pointed lines, assert any fixed-start one-leg null
pullback, prove phase coverage or a converse relative-phase inclusion,
or prove Heisenberg convexity, CK classification or the NY endpoint.
No raw HeisenbergPoint topology or measure instance or CC identification
is introduced. All topologies and volumes are the actual finite ordinary
product-coordinate structures.

The Source_inventory-authored complementary X chart retains its explicit
draft provenance and its adaptation of the earlier Y-chart algebra.
The same-space Jacobian null-image theorem retains Sebastien Gouezel's
pinned Mathlib Apache2 attribution. Product measures and their actual
rebracketing retain Floris van Doorn's attribution; measurable-equivalence
and restriction formulas retain Johannes Holzl's and Mario Carneiro's;
support and essential-phase neighborhood interfaces retain Jon Bannon's
and Jireh Loreaux's. Homeomorphism, open-product neighborhoods, real order
topology and polynomial calculus retain their original pinned Lean/
Mathlib contributor attribution, including Jeremy Avigad, Yury
Kudryashov, Patrick Massot and the owned modules' separately recorded
authors. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal

namespace RicciVerification.H3TwoLegPhasePropagation
noncomputable section
open H3TwoLeg EssentialPhase PhaseOpenInclusion

theorem contDiff_markedRebracket :
    ContDiff ℝ ⊤ (markedRebracket : CoordinateMarkedEndpoint→Legs) := by
  change ContDiff ℝ ⊤
    (fun z : CoordinateMarkedEndpoint => (z.1.1,(z.1.2,z.2)))
  fun_prop

/-- A global smooth augmented map sends arbitrary coordinate-null sets to null
sets. The canonical null-image theorem is instantiated only on Legs to Legs. -/
theorem smooth_augmented_image_null
    (F : Legs→CoordinateMarkedEndpoint) (hF : ContDiff ℝ ⊤ F)
    (Z : Set Legs) (hZ : (volume : Measure Legs) Z=0) :
    (volume : Measure CoordinateMarkedEndpoint) (F '' Z)=0 := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure Legs) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure Horizontal)
  let f : Legs→Legs := fun u => markedRebracket (F u)
  have hd : DifferentiableOn ℝ f Z :=
    (contDiff_markedRebracket.comp hF).contDiffOn.differentiableOn (by simp)
  have hraw : (volume : Measure Legs) (f '' Z)=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (volume : Measure Legs) hd hZ
  have himage :
      (volume : Measure Legs) (markedRebracket '' (F '' Z))=0 := by
    simpa only [f,Set.image_image,Function.comp_def] using hraw
  exact (volume_markedRebracket_image (F '' Z)).symm.trans himage

/-- Positive-width rectangle projection, with no measurability premise on E,
N or B and no assumed endpoint-image nullity. -/
theorem augmented_rectangle_null_projection
    (F : Legs→CoordinateMarkedEndpoint) (hF : ContDiff ℝ ⊤ F)
    (B : Set Legs) (E N : Set CoordinatePoint) (a b : ℝ) (hab : a<b)
    (herror : (volume : Measure Legs) (B\{u : Legs | (F u).1∈E})=0)
    (hrectangle : N ×ˢ Ioo a b⊆F '' B) :
    (volume : Measure CoordinatePoint) (N\E)=0 := by
  have hsub : (N\E) ×ˢ Ioo a b⊆
      F '' (B\{u : Legs | (F u).1∈E}) := by
    rintro c ⟨⟨hcN,hcE⟩,hcI⟩
    obtain ⟨u,huB,hu⟩ := hrectangle ⟨hcN,hcI⟩
    refine ⟨u,⟨huB,?_⟩,hu⟩
    intro huE
    have he : (F u).1=c.1 := congrArg Prod.fst hu
    exact hcE (he ▸ huE)
  have hnull : (volume : Measure CoordinateMarkedEndpoint)
      ((N\E) ×ˢ Ioo a b)=0 :=
    measure_mono_null hsub
      (smooth_augmented_image_null F hF (B\{u : Legs | (F u).1∈E}) herror)
  change ((volume : Measure CoordinatePoint).prod (volume : Measure ℝ))
    ((N\E) ×ˢ Ioo a b)=0 at hnull
  rw [Measure.prod_prod] at hnull
  have hI : 0<(volume : Measure ℝ) (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rcases mul_eq_zero.mp hnull with hNE | hIz
  · exact hNE
  · exact False.elim ((ne_of_gt hI) hIz)

/-- A genuine open-target patch homeomorphism constructs an actual open
endpoint rectangle inside the augmented image of B. No rectangle condition
is assumed by the eventual actual chart wrappers. -/
theorem open_patch_image_rectangle
    (F : Legs→CoordinateMarkedEndpoint) (U : Set Legs) (V : Set CoordinateMarkedEndpoint)
    (e : U≃ₜV) (he : ∀u : U,(e u : CoordinateMarkedEndpoint)=F (u : Legs))
    (hV : IsOpen V) (B : Set Legs) (hB : IsOpen B)
    (q : Legs) (hqB : q∈B) (hqU : q∈U) :
    ∃ (N : Set CoordinatePoint) (a b : ℝ),
      IsOpen N ∧ (F q).1∈N ∧ a<b ∧ N ×ˢ Ioo a b⊆F '' B := by
  let BU : Set U := (Subtype.val : U→Legs) ⁻¹' B
  have hBU : IsOpen BU := hB.preimage continuous_subtype_val
  let WV : Set V := e '' BU
  have hWV : IsOpen WV := e.isOpenMap BU hBU
  let W : Set CoordinateMarkedEndpoint := (Subtype.val : V→CoordinateMarkedEndpoint) '' WV
  have hW : IsOpen W := hV.isOpenMap_subtypeVal WV hWV
  let qU : U := ⟨q,hqU⟩
  have hqW : F q∈W := by
    exact ⟨e qU,⟨qU,hqB,rfl⟩,he qU⟩
  have hWimage : W⊆F '' B := by
    rintro c ⟨z,⟨u,huB,huz⟩,hz⟩
    refine ⟨(u : Legs),huB,?_⟩
    calc
      F (u : Legs)=(e u : CoordinateMarkedEndpoint) := (he u).symm
      _=(z : CoordinateMarkedEndpoint) :=
        congrArg (fun t : V => (t : CoordinateMarkedEndpoint)) huz
      _=c := hz
  obtain ⟨N,I,hN,hI,hqN,hqI,hNI⟩ :=
    isOpen_prod_iff.mp hW (F q).1 (F q).2 hqW
  obtain ⟨a,b,hab,habI⟩ := hI.exists_Ioo_subset ⟨(F q).2,hqI⟩
  refine ⟨N,a,b,hN,hqN,hab,?_⟩
  intro c hc
  exact hWimage (hNI ⟨hc.1,habI hc.2⟩)

/-- The generic local propagation step derives the endpoint neighborhood
and its null opposite-phase error from the actual patch geometry. -/
theorem phaseInterior_of_open_patch
    (F : Legs→CoordinateMarkedEndpoint) (hF : ContDiff ℝ ⊤ F)
    (U : Set Legs) (V : Set CoordinateMarkedEndpoint)
    (e : U≃ₜV) (he : ∀u : U,(e u : CoordinateMarkedEndpoint)=F (u : Legs))
    (hV : IsOpen V) (B : Set Legs) (hB : IsOpen B)
    (E : Set CoordinatePoint)
    (herror : (volume : Measure Legs) (B\{u : Legs | (F u).1∈E})=0)
    (q : Legs) (hqB : q∈B) (hqU : q∈U) :
    (F q).1∈phaseInterior (volume : Measure CoordinatePoint) E := by
  obtain ⟨N,a,b,hN,hqN,hab,hrectangle⟩ :=
    open_patch_image_rectangle F U V e he hV B hB q hqB hqU
  have hNE : (volume : Measure CoordinatePoint) (N\E)=0 :=
    augmented_rectangle_null_projection F hF B E N a b hab herror hrectangle
  exact (open_subset_phaseInterior_of_sdiff_null
    (volume : Measure CoordinatePoint) E N hN hNE) hqN

/-- Actual first-leg-y chart. No good-pointed-line or rectangle premise occurs. -/
theorem endpoint_mem_phaseInterior_yPatch
    (p : HeisenbergPoint 1) (B : Set Legs) (hB : IsOpen B) (E : Set CoordinatePoint)
    (herror : (volume : Measure Legs)
      (B\{u : Legs | pointCoordinates (endpoint p u.1 u.2)∈E})=0)
    (q : Legs) (hqB : q∈B) (hqY : q∈H3TwoLeg.sourcePatch) :
    pointCoordinates (endpoint p q.1 q.2)∈
      phaseInterior (volume : Measure CoordinatePoint) E := by
  exact phaseInterior_of_open_patch
    (H3TwoLeg.coordinateAugmented p) (H3TwoLeg.contDiff_coordinateAugmented p)
    H3TwoLeg.sourcePatch (H3TwoLeg.targetPatch p)
    (H3TwoLeg.augmentedPatchHomeomorph p)
    (H3TwoLeg.augmentedPatchHomeomorph_apply p)
    (H3TwoLeg.targetPatch_isOpen p) B hB E herror q hqB hqY

/-- Actual first-leg-x chart with the actual complementary inverse domain. -/
theorem endpoint_mem_phaseInterior_xPatch
    (p : HeisenbergPoint 1) (B : Set Legs) (hB : IsOpen B) (E : Set CoordinatePoint)
    (herror : (volume : Measure Legs)
      (B\{u : Legs | pointCoordinates (endpoint p u.1 u.2)∈E})=0)
    (q : Legs) (hqB : q∈B) (hqX : q∈H3TwoLegXChart.sourcePatch) :
    pointCoordinates (endpoint p q.1 q.2)∈
      phaseInterior (volume : Measure CoordinatePoint) E := by
  exact phaseInterior_of_open_patch
    (H3TwoLegXChart.coordinateAugmented p) (H3TwoLegXChart.contDiff_coordinateAugmented p)
    H3TwoLegXChart.sourcePatch (H3TwoLegXChart.targetPatch p)
    (H3TwoLegXChart.augmentedPatchHomeomorph p)
    (H3TwoLegXChart.augmentedPatchHomeomorph_apply p)
    (H3TwoLegXChart.targetPatch_isOpen p) B hB E herror q hqB hqX

/-- Both actual patches cover every nonzero total horizontal displacement.
No assertion is made for the complementary zero-displacement locus. -/
theorem endpoint_mem_phaseInterior_nonzero
    (p : HeisenbergPoint 1) (B : Set Legs) (hB : IsOpen B) (E : Set CoordinatePoint)
    (herror : (volume : Measure Legs)
      (B\{u : Legs | pointCoordinates (endpoint p u.1 u.2)∈E})=0)
    (q : Legs) (hqB : q∈B) (hq : q.1+q.2≠(0 : Horizontal)) :
    pointCoordinates (endpoint p q.1 q.2)∈
      phaseInterior (volume : Measure CoordinatePoint) E := by
  rcases (H3TwoLegXChart.sourcePatches_cover q).mp hq with hY | hX
  · exact endpoint_mem_phaseInterior_yPatch p B hB E herror q hqB hY
  · exact endpoint_mem_phaseInterior_xPatch p B hB E herror q hqB hX

theorem endpoint_image_nonzero_subset_phaseInterior
    (p : HeisenbergPoint 1) (B : Set Legs) (hB : IsOpen B) (E : Set CoordinatePoint)
    (herror : (volume : Measure Legs)
      (B\{u : Legs | pointCoordinates (endpoint p u.1 u.2)∈E})=0) :
    (fun q : Legs => pointCoordinates (endpoint p q.1 q.2)) ''
        (B∩{q : Legs | q.1+q.2≠(0 : Horizontal)})⊆
      phaseInterior (volume : Measure CoordinatePoint) E := by
  rintro x ⟨q,⟨hqB,hq⟩,rfl⟩
  exact endpoint_mem_phaseInterior_nonzero p B hB E herror q hqB hq

end
end RicciVerification.H3TwoLegPhasePropagation

#print axioms RicciVerification.H3TwoLegPhasePropagation.contDiff_markedRebracket
#print axioms RicciVerification.H3TwoLegPhasePropagation.smooth_augmented_image_null
#print axioms RicciVerification.H3TwoLegPhasePropagation.augmented_rectangle_null_projection
#print axioms RicciVerification.H3TwoLegPhasePropagation.open_patch_image_rectangle
#print axioms RicciVerification.H3TwoLegPhasePropagation.phaseInterior_of_open_patch
#print axioms RicciVerification.H3TwoLegPhasePropagation.endpoint_mem_phaseInterior_yPatch
#print axioms RicciVerification.H3TwoLegPhasePropagation.endpoint_mem_phaseInterior_xPatch
#print axioms RicciVerification.H3TwoLegPhasePropagation.endpoint_mem_phaseInterior_nonzero
#print axioms RicciVerification.H3TwoLegPhasePropagation.endpoint_image_nonzero_subset_phaseInterior