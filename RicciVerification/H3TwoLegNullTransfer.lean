module

public import RicciVerification.H3TwoLegTopology
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinate null-preimage transfer for the actual H3 two-leg endpoint.
This implements the twelve-declaration unexecuted mathematical_review AI
draft, with primary namespace and canonical product-instance elaboration fixes.
Its author also drafted the upstream algebraic and topological charts and
is excluded from independent complete-body reviews of this implementation.
The author has not run Lean, SSH, native checks, logs or Comparator.

The same-space Jacobian null-image theorem is reused from pinned Mathlib
(Sebastien Gouezel); product/Fubini and additive Haar infrastructure from
Floris van Doorn; measurable-equivalence map formulas from Johannes Holzl
and Mario Carneiro; EqHaar from Floris van Doorn and Sebastien Gouezel; and
differentiable composition from Jeremy Avigad, Sebastien Gouezel and Yury
Kudryashov. All retain their original Apache2 attribution. No CC topology,
intrinsic H3 measure instance, phase propagation or classification is asserted. -/
@[expose] public section
set_option autoImplicit false

open Set MeasureTheory MeasureTheory.Measure

namespace RicciVerification.H3TwoLeg
noncomputable section

/-- Reassociation only:
(((X,Y),Z),b) maps to ((X,Y),(Z,b)). -/
def markedRebracket : CoordinateMarkedEndpoint ≃ᵐ Legs :=
  MeasurableEquiv.prodAssoc

theorem contDiff_markedRebracket_symm :
    ContDiff ℝ ⊤
      (markedRebracket.symm : Legs → CoordinateMarkedEndpoint) := by
  change ContDiff ℝ ⊤
    (fun u : Legs => ((u.1,u.2.1),u.2.2))
  fun_prop

/-- Valid for arbitrary sets, using the measurable-equivalence map API. -/
theorem volume_markedRebracket_preimage (A : Set Legs) :
    (volume : Measure CoordinateMarkedEndpoint)
        (markedRebracket ⁻¹' A) =
      (volume : Measure Legs) A := by
  have hm :
      MeasurePreserving markedRebracket
        (volume : Measure CoordinateMarkedEndpoint)
        (volume : Measure Legs) := by
    simpa only [markedRebracket] using
      (volume_preserving_prodAssoc
        (α₁ := ℝ × ℝ) (β₁ := ℝ) (γ₁ := ℝ))
  calc
    (volume : Measure CoordinateMarkedEndpoint)
        (markedRebracket ⁻¹' A) =
      ((volume : Measure CoordinateMarkedEndpoint).map
        markedRebracket) A :=
      (markedRebracket.map_apply A).symm
    _ = (volume : Measure Legs) A := by
      rw [hm.map_eq]

theorem volume_markedRebracket_image
    (A : Set CoordinateMarkedEndpoint) :
    (volume : Measure Legs) (markedRebracket '' A) =
      (volume : Measure CoordinateMarkedEndpoint) A := by
  have h :=
    volume_markedRebracket_preimage (markedRebracket '' A)
  rw [Set.preimage_image_eq A markedRebracket.injective] at h
  exact h.symm

/-- Null-image transfer for the actual inverse chart.
The Jacobian theorem below is applied only to f : Legs to Legs. -/
theorem coordinateInverse_image_null
    (p : HeisenbergPoint 1)
    (A : Set CoordinateMarkedEndpoint)
    (hA : (volume : Measure CoordinateMarkedEndpoint) A = 0)
    (hAt : A ⊆ targetPatch p) :
    (volume : Measure Legs) (coordinateInverse p '' A) = 0 := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure Legs) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure Horizontal)
  let B : Set Legs := markedRebracket '' A
  let f : Legs → Legs :=
    fun z => coordinateInverse p (markedRebracket.symm z)
  have hleft (c : CoordinateMarkedEndpoint) :
      markedRebracket.symm (markedRebracket c) = c :=
    markedRebracket.toEquiv.symm_apply_apply c
  have hB : (volume : Measure Legs) B = 0 := by
    dsimp only [B]
    rw [volume_markedRebracket_image, hA]
  have hmaps :
      MapsTo
        (markedRebracket.symm : Legs → CoordinateMarkedEndpoint)
        B (targetPatch p) := by
    rintro z ⟨c,hc,rfl⟩
    rw [hleft c]
    exact hAt hc
  have hd1 :
      DifferentiableOn ℝ (coordinateInverse p) (targetPatch p) :=
    (contDiffOn_coordinateInverse p).differentiableOn (by simp)
  have hd2 :
      DifferentiableOn ℝ
        (markedRebracket.symm : Legs → CoordinateMarkedEndpoint) B :=
    contDiff_markedRebracket_symm.contDiffOn.differentiableOn
      (by simp)
  have hd : DifferentiableOn ℝ f B :=
    hd1.comp hd2 hmaps
  have hnull : (volume : Measure Legs) (f '' B) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (volume : Measure Legs) hd hB
  have himage : f '' B = coordinateInverse p '' A := by
    ext u
    constructor
    · rintro ⟨z,⟨c,hc,rfl⟩,hu⟩
      refine ⟨c,hc,?_⟩
      simpa only [f,hleft] using hu
    · rintro ⟨c,hc,hu⟩
      refine ⟨markedRebracket c,⟨c,hc,rfl⟩,?_⟩
      simpa only [f,hleft] using hu
  rw [himage] at hnull
  exact hnull

/-- No measurability hypothesis on N is needed. -/
theorem endpoint_null_product
    (N : Set CoordinatePoint)
    (hN : (volume : Measure CoordinatePoint) N = 0) :
    (volume : Measure CoordinateMarkedEndpoint)
      (N ×ˢ (univ : Set ℝ)) = 0 := by
  change
    ((volume : Measure CoordinatePoint).prod
      (volume : Measure ℝ)) (N ×ˢ (univ : Set ℝ)) = 0
  rw [Measure.prod_prod, hN, zero_mul]

def sourceYSum : Legs →ₗ[ℝ] ℝ where
  toFun u := u.1.2+u.2.2
  map_add' u v := by
    change
      (u.1.2+v.1.2)+(u.2.2+v.2.2) =
        (u.1.2+u.2.2)+(v.1.2+v.2.2)
    ring
  map_smul' a u := by
    change
      a*u.1.2+a*u.2.2 = a*(u.1.2+u.2.2)
    ring

theorem sourceYSum_ker_ne_top :
    LinearMap.ker sourceYSum ≠ ⊤ := by
  intro htop
  have hu :
      (((0 : ℝ),1),((0 : ℝ),0)) ∈
        LinearMap.ker sourceYSum := by
    rw [htop]
    trivial
  change (1 : ℝ)+0 = 0 at hu
  norm_num at hu

theorem sourcePatch_compl_null :
    (volume : Measure Legs) sourcePatchᶜ = 0 := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure Legs) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure Horizontal)
  classical
  have he :
      sourcePatchᶜ =
        (LinearMap.ker sourceYSum : Set Legs) := by
    ext u
    change
      (¬ (u.1.2+u.2.2 ≠ 0)) ↔ u.1.2+u.2.2 = 0
    exact not_not
  rw [he]
  exact addHaar_submodule (volume : Measure Legs)
    (LinearMap.ker sourceYSum) sourceYSum_ker_ne_top

/-- Exact algebraic identification of the preimage inside the good patch. -/
theorem endpoint_preimage_within_sourcePatch
    (p : HeisenbergPoint 1) (N : Set CoordinatePoint) :
    sourcePatch ∩
        {u : Legs |
          pointCoordinates (endpoint p u.1 u.2) ∈ N} =
      coordinateInverse p ''
        ((N ×ˢ (univ : Set ℝ)) ∩ targetPatch p) := by
  ext u
  constructor
  · rintro ⟨hu,hN⟩
    refine ⟨coordinateAugmented p u,?_,
      coordinateInverse_coordinateAugmented p u hu⟩
    refine ⟨⟨?_,mem_univ _⟩,coordinateAugmented_mem p hu⟩
    change pointCoordinates (endpoint p u.1 u.2) ∈ N
    exact hN
  · rintro ⟨c,hc,rfl⟩
    refine ⟨coordinateInverse_mem p hc.2,?_⟩
    have he := congrArg
      (fun z : CoordinateMarkedEndpoint => z.1)
      (coordinateAugmented_coordinateInverse p c hc.2)
    change
      (coordinateAugmented p (coordinateInverse p c)).1 ∈ N
    rw [he]
    exact hc.1.1

/-- The actual two-leg endpoint has null preimage for every coordinate-null set. -/
theorem endpoint_coordinates_preimage_null
    (p : HeisenbergPoint 1) (N : Set CoordinatePoint)
    (hN : (volume : Measure CoordinatePoint) N = 0) :
    (volume : Measure Legs)
      {u : Legs |
        pointCoordinates (endpoint p u.1 u.2) ∈ N} = 0 := by
  classical
  let A : Set CoordinateMarkedEndpoint :=
    (N ×ˢ (univ : Set ℝ)) ∩ targetPatch p
  have hprod :
      (volume : Measure CoordinateMarkedEndpoint)
        (N ×ˢ (univ : Set ℝ)) = 0 :=
    endpoint_null_product N hN
  have hA : (volume : Measure CoordinateMarkedEndpoint) A = 0 :=
    measure_mono_null (by intro c hc; exact hc.1) hprod
  have hAt : A ⊆ targetPatch p := by
    intro c hc
    exact hc.2
  have hInv :
      (volume : Measure Legs) (coordinateInverse p '' A) = 0 :=
    coordinateInverse_image_null p A hA hAt
  have hsub :
      {u : Legs |
        pointCoordinates (endpoint p u.1 u.2) ∈ N} ⊆
        sourcePatchᶜ ∪ coordinateInverse p '' A := by
    intro u hu
    by_cases hs : u ∈ sourcePatch
    · right
      have hm :
          u ∈ sourcePatch ∩
            {u : Legs |
              pointCoordinates (endpoint p u.1 u.2) ∈ N} :=
        ⟨hs,hu⟩
      rw [endpoint_preimage_within_sourcePatch p N] at hm
      exact hm
    · left
      exact hs
  exact measure_mono_null hsub
    (measure_union_null sourcePatch_compl_null hInv)

/-- One-way Fubini needs no extra measurability premise on N. -/
theorem ae_ae_endpoint_avoids_null
    (p : HeisenbergPoint 1) (N : Set CoordinatePoint)
    (hN : (volume : Measure CoordinatePoint) N = 0) :
    ∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,
        pointCoordinates (endpoint p v w) ∉ N := by
  have h :
      ∀ᵐ u : Legs ∂volume,
        pointCoordinates (endpoint p u.1 u.2) ∉ N := by
    apply ae_iff.mpr
    simpa only [not_not] using
      endpoint_coordinates_preimage_null p N hN
  exact ae_ae_of_ae_prod h

end
end RicciVerification.H3TwoLeg

#print axioms RicciVerification.H3TwoLeg.markedRebracket
#print axioms RicciVerification.H3TwoLeg.contDiff_markedRebracket_symm
#print axioms RicciVerification.H3TwoLeg.volume_markedRebracket_preimage
#print axioms RicciVerification.H3TwoLeg.volume_markedRebracket_image
#print axioms RicciVerification.H3TwoLeg.coordinateInverse_image_null
#print axioms RicciVerification.H3TwoLeg.endpoint_null_product
#print axioms RicciVerification.H3TwoLeg.sourceYSum
#print axioms RicciVerification.H3TwoLeg.sourceYSum_ker_ne_top
#print axioms RicciVerification.H3TwoLeg.sourcePatch_compl_null
#print axioms RicciVerification.H3TwoLeg.endpoint_preimage_within_sourcePatch
#print axioms RicciVerification.H3TwoLeg.endpoint_coordinates_preimage_null
#print axioms RicciVerification.H3TwoLeg.ae_ae_endpoint_avoids_null