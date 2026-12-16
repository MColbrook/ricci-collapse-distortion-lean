module

/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
The explicit complementary implicit-data record below adapts the pinned
Mathlib.Analysis.Calculus.Implicit definition, preserving its attribution.
Primary Codex AI supplied the surrounding null-pullback argument.
-/

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! Null pullbacks by actual finite-dimensional strict submersions.

Primary Codex AI authored this proof. The chosen complementary projection
and derivative equivalence are constructed by the canonical implicit-data
supplier from a surjective strict derivative. No inverse-regularity or
null-pullback hypothesis is assumed. Normalizing the augmented derivative
gives the identity. The canonical Jacobian lower-volume estimate then
forces each local pullback of a null set to be null. A countable open
subcover globalizes the conclusion. The source set need not be measurable.

Reuse and attribution: Yury Kudryashov's implicit-function/complemented-map
interfaces; Sebastien Gouezel's Jacobian lower-volume estimate; the pinned
Haar disintegration and product-measure interfaces; and the original
Mathlib Lindelof contributors. Their Apache 2.0 notices and the exact
pinned source files remain authoritative. The local argument uses the
kernel-checked numerical constant 1/2 and ordinary norm_num proofs.

This is a general measure lemma. It does not assume or prove the missing
CK surface geometry, phase coverage, classification or a NY estimate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace RicciVerification.SubmersionNullPreimage
noncomputable section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) (ν : Measure F) [IsAddHaarMeasure μ] [IsAddHaarMeasure ν]

/-- One open neighborhood works for every measurable target null set.
The complement, augmentation and volume lower bound are derived. -/
theorem exists_open_null_pullback_neighborhood
    {f : E→F} {f' : E→L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hsurj : f'.range=⊤) :
    ∃U : Set E,IsOpen U ∧ a∈U ∧
      ∀N : Set F,MeasurableSet N → ν N=0 → μ (U∩f ⁻¹' N)=0 := by
  classical
  let P : E→L[ℝ]f'.ker :=
    Classical.choose f'.ker_closedComplemented_of_finiteDimensional_range
  have hP := Classical.choose_spec f'.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ E F f'.ker := {
    leftFun := f
    leftDeriv := f'
    rightFun := fun x => P (x-a)
    rightDeriv := P
    pt := a
    hasStrictFDerivAt_leftFun := hf
    hasStrictFDerivAt_rightFun :=
      P.comp_hasStrictFDerivAt ((hasStrictFDerivAt_id a).sub_const a)
    range_leftDeriv := hsurj
    range_rightDeriv := LinearMap.range_eq_of_proj hP
    isCompl_ker := LinearMap.isCompl_of_proj hP }
  let q : E≃L[ℝ](F×f'.ker) :=
    φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
      φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
  let g : E→E := fun x => q.symm (φ.prodFun x)
  have hφpt : φ.pt=a := rfl
  have hφleft : φ.leftFun=f := rfl
  have hφder : HasStrictFDerivAt φ.prodFun q.toContinuousLinearMap a := by
    have hh := φ.hasStrictFDerivAt
    rw [hφpt] at hh
    exact hh
  have hg : HasStrictFDerivAt g
      (q.symm.toContinuousLinearMap.comp q.toContinuousLinearMap) a :=
    q.symm.toContinuousLinearMap.comp_hasStrictFDerivAt hφder
  have hid : q.symm.toContinuousLinearMap.comp q.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ E := by
    ext x
    exact q.symm_apply_apply x
  rw [hid] at hg
  have hm : ((1/2 : NNReal) : ENNReal)<
      ENNReal.ofReal |(ContinuousLinearMap.id ℝ E).det| := by
    norm_num [ContinuousLinearMap.det]
  obtain ⟨δ,hδbound,hδpos⟩ :=
    ((mul_le_addHaar_image_of_lt_det μ (ContinuousLinearMap.id ℝ E) hm).and
      self_mem_nhdsWithin).exists
  obtain ⟨W,hWa,hWapprox⟩ := hg.approximates_deriv_on_nhds (Or.inr hδpos)
  obtain ⟨U,hUW,hUo,haU⟩ := mem_nhds_iff.mp hWa
  refine ⟨U,hUo,haU,?_⟩
  intro N hN hnull
  let κ : Measure f'.ker := addHaar
  let ρ : Measure (F×f'.ker) := ν.prod κ
  let L : E→ₗ[ℝ](F×f'.ker) := q.toLinearEquiv.toLinearMap
  obtain ⟨c,_hc,hmap⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ρ q.surjective
  have hlinearNull : μ (q ⁻¹' (N×ˢ(univ : Set f'.ker)))=0 := by
    calc
      _=(μ.map q) (N×ˢ(univ : Set f'.ker)) :=
        (Measure.map_apply q.continuous.measurable (hN.prod MeasurableSet.univ)).symm
      _=(c • ρ) (N×ˢ(univ : Set f'.ker)) := by
        change (μ.map L) _=_
        rw [hmap]
      _=0 := by
        simp only [smul_apply,smul_eq_mul,ρ,Measure.prod_prod,hnull,zero_mul,mul_zero]
  have hsub : g '' (U∩f ⁻¹' N)⊆q ⁻¹' (N×ˢ(univ : Set f'.ker)) := by
    rintro y ⟨x,⟨_hxU,hxN⟩,rfl⟩
    change q (q.symm (φ.prodFun x))∈N×ˢ(univ : Set f'.ker)
    rw [q.apply_symm_apply]
    constructor
    · simpa only [ImplicitFunctionData.prodFun_apply,hφleft,Set.mem_preimage] using hxN
    · exact mem_univ _
  have himage : μ (g '' (U∩f ⁻¹' N))=0 := measure_mono_null hsub hlinearNull
  have hlower := hδbound (U∩f ⁻¹' N) g
    (hWapprox.mono_set (inter_subset_left.trans hUW))
  have hz : ((1/2 : NNReal) : ENNReal)*μ (U∩f ⁻¹' N)=0 :=
    le_antisymm (by simpa only [himage] using hlower) zero_le
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- A pointwise strict submersion pulls back every measurable Haar-null set
to a null set, on an arbitrary source set. No injectivity is assumed. -/
theorem null_pullback_of_strict_submersion
    {f : E→F} (S : Set E)
    (hsubm : ∀x∈S,∃f' : E→L[ℝ] F,HasStrictFDerivAt f f' x ∧ f'.range=⊤)
    (N : Set F) (hN : MeasurableSet N) (hnull : ν N=0) :
    μ (S∩f ⁻¹' N)=0 := by
  classical
  have hlocal : ∀x : S,∃U : Set E,IsOpen U ∧ (x : E)∈U ∧ μ (U∩f ⁻¹' N)=0 := by
    intro x
    obtain ⟨f',hf,hsurj⟩ := hsubm x.val x.property
    obtain ⟨U,hUo,hxU,hall⟩ := exists_open_null_pullback_neighborhood μ ν hf hsurj
    exact ⟨U,hUo,hxU,hall N hN hnull⟩
  choose U hUo hxU hUnull using hlocal
  have hcover : S⊆⋃x : S,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨C,hC,hCS⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hUo hcover
  letI : Countable C := hC.to_subtype
  have hUnion : μ (⋃i : C,U i.val∩f ⁻¹' N)=0 :=
    measure_iUnion_null (fun i : C => hUnull i.val)
  apply measure_mono_null ?_ hUnion
  rintro x ⟨hxS,hxN⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hCS hxS)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi,hxN⟩

end
end RicciVerification.SubmersionNullPreimage

#print axioms RicciVerification.SubmersionNullPreimage.exists_open_null_pullback_neighborhood
#print axioms RicciVerification.SubmersionNullPreimage.null_pullback_of_strict_submersion
