module

public import RicciVerification.TransverseFamiliesLinear
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Local intersection coordinates for transverse C1 families.

Author: Codex AI agent lean_reuse_review, exclusively authorized to author
this NEW unexecuted module. The author previously participated in the CK5.7
strategy, coordinate-chart derivation and read-only reviews of upstream
source, charge, flow and phase modules. This authorship excludes the author
from independent complete-body review of this module; it does not change the
scope of earlier read-only reviews. No Lean, native check, SSH, native log,
kernel or Comparator was executed by the author for this draft.

The family order is PARAMETER FIRST: Phi : A x M -> X and gamma : B x N -> X.
At one actual intersection, the difference of the two submanifold derivatives
is an actual continuous linear equivalence. Both TOTAL family derivatives
are surjective. The separately authored TransverseFamiliesLinear supplier
derives the two opposite-coordinate surjections; neither a neighborhood
submersion nor an intersection map is assumed.

The canonical C1 implicit function is constructed once. Surjectivity persists
near its base derivatives by a finite-dimensional continuous right inverse
and openness of invertibility. ONE common open parameter product then pays
the intersection identity, both strict slice submersions and prescribed
surface/line coordinate windows. The local maps are extended by zero outside
that product: they are globally measurable, while C1 regularity and strict
submersivity are asserted only on the actual open product. This addresses
the measurable-map premises of SurfaceLineMassTransfer without assuming
global regularity of the canonical implicit function.

For N = real, the returned identity, surface-coordinate membership and two
strict-submersion fields have the exact parameter order used by
SurfaceLineMassTransfer. Measurability of the original families, phase-full
surface errors, positivity of a parameter family and the resulting line
mass are separate inputs/results of that measure theorem. No admissible
Heisenberg surface, phase coverage, convexity, classification or NY bound
is asserted here.

The implicit C1 API retains Winston Yin's 2025 Apache 2.0 attribution;
the underlying implicit/strict-derivative framework retains Yury
Kudryashov's 2020 attribution and Heather Macbeth's inverse-function
smoothness credit. Finite-dimensional continuous right inverses, open
continuous-linear equivalences, product derivatives and measurable
piecewise maps retain the pinned Mathlib contributors' original Apache 2.0
notices, including Jeremy Avigad, Sebastien Gouezel, Eric Wieser, Mario
Carneiro and Johannes Hoelzl. The imported two linear proofs retain
primary Codex authorship and the separately disclosed research provenance.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciVerification.TransverseFamiliesIntersection
noncomputable section

section Operator

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]

/-- Surjectivity persists near a continuous linear map with finite-dimensional
codomain. A fixed actual continuous right inverse reduces this to the
canonical open set of invertible endomorphisms. -/
theorem eventually_surjective
    (L : E →L[ℝ] F) (hL : Function.Surjective L) :
    ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, Function.Surjective L' := by
  obtain ⟨R,hR⟩ := L.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hL)
  have hc : Continuous (fun L' : E →L[ℝ] F => L'.comp R) :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_right R).continuous
  have ho : IsOpen {L' : E →L[ℝ] F | (L'.comp R).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hc
  have hmem : (L.comp R).IsInvertible := by
    rw [hR]
    simpa using (ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ F))
  filter_upwards [ho.mem_nhds hmem] with L' hL'
  intro y
  obtain ⟨z,hz⟩ := hL'.surjective y
  exact ⟨R z,hz⟩

end Operator

section Coordinates

variable {A B M N : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [CompleteSpace A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [CompleteSpace N] [MeasurableSpace N] [BorelSpace N]

/-- The derivative of the surface coordinate with respect to the line-family
parameter, in the actual parameter-first product. -/
def firstParameterDerivative (H : A×B → M×N) (q : A×B) : B →L[ℝ] M :=
  (ContinuousLinearMap.fst ℝ M N).comp
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ A B))

/-- The derivative of the line coordinate with respect to the surface-family
parameter. -/
def secondParameterDerivative (H : A×B → M×N) (q : A×B) : A →L[ℝ] N :=
  (ContinuousLinearMap.snd ℝ M N).comp
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ A B))

/-- One C1 implicit map with two derived base surjections has both partial
surjections and C1 regularity on ONE neighborhood of the parameter pair. -/
theorem eventually_partial_submersions
    (H : A×B → M×N) (q0 : A×B) (hH : ContDiffAt ℝ 1 H q0)
    (hfirst : Function.Surjective (firstParameterDerivative H q0))
    (hsecond : Function.Surjective (secondParameterDerivative H q0)) :
    ∀ᶠ q : A×B in 𝓝 q0,
      ContDiffAt ℝ 1 H q ∧
        Function.Surjective (firstParameterDerivative H q) ∧
          Function.Surjective (secondParameterDerivative H q) := by
  have hd : ContinuousAt (fderiv ℝ H) q0 :=
    hH.continuousAt_fderiv (by norm_num)
  have hpreB : Continuous
      (fun L : A×B →L[ℝ] M×N => L.comp (ContinuousLinearMap.inr ℝ A B)) :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_right
      (ContinuousLinearMap.inr ℝ A B)).continuous
  have hpostM : Continuous
      (fun L : B →L[ℝ] M×N => (ContinuousLinearMap.fst ℝ M N).comp L) :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_left
      (ContinuousLinearMap.fst ℝ M N)).continuous
  have hcfirst : ContinuousAt (firstParameterDerivative H) q0 := by
    change ContinuousAt (fun q : A×B => (ContinuousLinearMap.fst ℝ M N).comp
      ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ A B))) q0
    exact (hpostM.comp hpreB).continuousAt.comp hd
  have hpreA : Continuous
      (fun L : A×B →L[ℝ] M×N => L.comp (ContinuousLinearMap.inl ℝ A B)) :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_right
      (ContinuousLinearMap.inl ℝ A B)).continuous
  have hpostN : Continuous
      (fun L : A →L[ℝ] M×N => (ContinuousLinearMap.snd ℝ M N).comp L) :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_left
      (ContinuousLinearMap.snd ℝ M N)).continuous
  have hcsecond : ContinuousAt (secondParameterDerivative H) q0 := by
    change ContinuousAt (fun q : A×B => (ContinuousLinearMap.snd ℝ M N).comp
      ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ A B))) q0
    exact (hpostN.comp hpreA).continuousAt.comp hd
  have htfirst : Tendsto (firstParameterDerivative H)
      (𝓝 q0) (𝓝 (firstParameterDerivative H q0)) := hcfirst
  have htsecond : Tendsto (secondParameterDerivative H)
      (𝓝 q0) (𝓝 (secondParameterDerivative H q0)) := hcsecond
  filter_upwards [hH.eventually (by norm_num),
    htfirst.eventually (eventually_surjective _ hfirst),
    htsecond.eventually (eventually_surjective _ hsecond)] with q hq hqfirst hqsecond
  exact ⟨hq,hqfirst,hqsecond⟩

/-- Measurable local coordinates from a single C1 map. The extension is zero
outside the constructed open product, and agrees with H throughout it.
The two strict-submersion fields are conclusions, not hypotheses on a
neighborhood. W and both coordinate windows can be prescribed. -/
theorem exists_measurable_partial_chart
    (H : A×B → M×N) (a0 : A) (b0 : B)
    (hH : ContDiffAt ℝ 1 H (a0,b0))
    (hfirst : Function.Surjective (firstParameterDerivative H (a0,b0)))
    (hsecond : Function.Surjective (secondParameterDerivative H (a0,b0)))
    (W : Set (A×B)) (hW : W∈𝓝 (a0,b0))
    (VM : Set M) (VN : Set N) (hVM : IsOpen VM) (hVN : IsOpen VN)
    (hm0 : (H (a0,b0)).1∈VM) (hn0 : (H (a0,b0)).2∈VN) :
    ∃ (UA : Set A) (UB : Set B) (ψ : A×B → M) (τ : A×B → N),
      IsOpen UA ∧ IsOpen UB ∧ a0∈UA ∧ b0∈UB ∧ UA×ˢUB⊆W ∧
        Measurable ψ ∧ Measurable τ ∧
          (∀q∈UA×ˢUB,ψ q=(H q).1 ∧ τ q=(H q).2) ∧
          (∀q∈UA×ˢUB,ContDiffAt ℝ 1 ψ q ∧ ContDiffAt ℝ 1 τ q) ∧
          (∀a∈UA,∀b∈UB,ψ (a,b)∈VM) ∧
          (∀a∈UA,∀b∈UB,τ (a,b)∈VN) ∧
          (∀a∈UA,∀b∈UB,∃D : B→L[ℝ] M,
            HasStrictFDerivAt (fun y => ψ (a,y)) D b ∧ D.range=⊤) ∧
          (∀b∈UB,∀a∈UA,∃D : A→L[ℝ] N,
            HasStrictFDerivAt (fun x => τ (x,b)) D a ∧ D.range=⊤) := by
  classical
  have ht : Tendsto H (𝓝 (a0,b0)) (𝓝 (H (a0,b0))) := hH.continuousAt
  have hv : ∀ᶠ q : A×B in 𝓝 (a0,b0),H q∈VM×ˢVN :=
    ht.eventually ((hVM.prod hVN).mem_nhds ⟨hm0,hn0⟩)
  let G : Set (A×B) := {q | q∈W ∧ ContDiffAt ℝ 1 H q ∧
    Function.Surjective (firstParameterDerivative H q) ∧
      Function.Surjective (secondParameterDerivative H q) ∧ H q∈VM×ˢVN}
  have hG : G∈𝓝 (a0,b0) := by
    filter_upwards [hW,eventually_partial_submersions H (a0,b0) hH hfirst hsecond,hv]
      with q hqW hqH hqV
    exact ⟨hqW,hqH.1,hqH.2.1,hqH.2.2,hqV⟩
  obtain ⟨O,hOG,hOo,hqO⟩ := mem_nhds_iff.mp hG
  obtain ⟨UA,UB,hUA,hUB,ha0,hb0,hprod⟩ := isOpen_prod_iff.mp hOo a0 b0 hqO
  let U : Set (A×B) := UA×ˢUB
  have hUo : IsOpen U := hUA.prod hUB
  have hgood (q : A×B) (hq : q∈U) :
      q∈W ∧ ContDiffAt ℝ 1 H q ∧
        Function.Surjective (firstParameterDerivative H q) ∧
          Function.Surjective (secondParameterDerivative H q) ∧ H q∈VM×ˢVN :=
    hOG (hprod hq)
  have hHcont : ContinuousOn H U := by
    intro q hq
    exact (hgood q hq).2.1.continuousAt.continuousWithinAt
  let J : A×B → M×N := U.piecewise H (fun _ => 0)
  have hJmeas : Measurable J :=
    hHcont.measurable_piecewise continuous_const.continuousOn hUo.measurableSet
  have hJ_eq (q : A×B) (hq : q∈U) : J q=H q := by
    simp [J,hq]
  have hJ_event (q : A×B) (hq : q∈U) : J=ᶠ[𝓝 q] H := by
    filter_upwards [hUo.mem_nhds hq] with z hz
    exact hJ_eq z hz
  have hJcd (q : A×B) (hq : q∈U) : ContDiffAt ℝ 1 J q :=
    (hgood q hq).2.1.congr_of_eventuallyEq (hJ_event q hq)
  refine ⟨UA,UB,(fun q => (J q).1),(fun q => (J q).2),
    hUA,hUB,ha0,hb0,(fun q hq => (hgood q hq).1),
    hJmeas.fst,hJmeas.snd,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact ⟨congrArg Prod.fst (hJ_eq q hq),congrArg Prod.snd (hJ_eq q hq)⟩
  · intro q hq
    exact ⟨(hJcd q hq).fst,(hJcd q hq).snd⟩
  · intro a ha b hb
    change (J (a,b)).1∈VM
    rw [hJ_eq (a,b) ⟨ha,hb⟩]
    exact (hgood (a,b) ⟨ha,hb⟩).2.2.2.2.1
  · intro a ha b hb
    change (J (a,b)).2∈VN
    rw [hJ_eq (a,b) ⟨ha,hb⟩]
    exact (hgood (a,b) ⟨ha,hb⟩).2.2.2.2.2
  · intro a ha b hb
    have hh : HasStrictFDerivAt H (fderiv ℝ H (a,b)) (a,b) :=
      (hgood (a,b) ⟨ha,hb⟩).2.1.hasStrictFDerivAt_fderiv (by norm_num)
    have hi : HasStrictFDerivAt (fun y : B => (a,y))
        (ContinuousLinearMap.inr ℝ A B) b := by
      simpa only [ContinuousLinearMap.inr,id_eq] using
        (hasStrictFDerivAt_const a b).prodMk (hasStrictFDerivAt_id b)
    have hs : HasStrictFDerivAt (fun y : B => (H (a,y)).1)
        (firstParameterDerivative H (a,b)) b := by
      simpa only [firstParameterDerivative] using (hh.comp b hi).fst
    have he : (fun y : B => (H (a,y)).1)=ᶠ[𝓝 b]
        (fun y : B => (J (a,y)).1) := by
      filter_upwards [hUB.mem_nhds hb] with y hy
      exact congrArg Prod.fst (hJ_eq (a,y) ⟨ha,hy⟩).symm
    exact ⟨firstParameterDerivative H (a,b),hs.congr_of_eventuallyEq he,
      LinearMap.range_eq_top.mpr (hgood (a,b) ⟨ha,hb⟩).2.2.1⟩
  · intro b hb a ha
    have hh : HasStrictFDerivAt H (fderiv ℝ H (a,b)) (a,b) :=
      (hgood (a,b) ⟨ha,hb⟩).2.1.hasStrictFDerivAt_fderiv (by norm_num)
    have hi : HasStrictFDerivAt (fun x : A => (x,b))
        (ContinuousLinearMap.inl ℝ A B) a := by
      simpa only [ContinuousLinearMap.inl,id_eq] using
        (hasStrictFDerivAt_id a).prodMk (hasStrictFDerivAt_const b a)
    have hs : HasStrictFDerivAt (fun x : A => (H (x,b)).2)
        (secondParameterDerivative H (a,b)) a := by
      simpa only [secondParameterDerivative] using (hh.comp a hi).snd
    have he : (fun x : A => (H (x,b)).2)=ᶠ[𝓝 a]
        (fun x : A => (J (x,b)).2) := by
      filter_upwards [hUA.mem_nhds ha] with x hx
      exact congrArg Prod.snd (hJ_eq (x,b) ⟨hx,hb⟩).symm
    exact ⟨secondParameterDerivative H (a,b),hs.congr_of_eventuallyEq he,
      LinearMap.range_eq_top.mpr (hgood (a,b) ⟨ha,hb⟩).2.2.2.1⟩

end Coordinates

section Families

variable {A B M N X : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [CompleteSpace A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [CompleteSpace N] [MeasurableSpace N] [BorelSpace N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [CompleteSpace X]

/-- Actual local intersection coordinates for parameter-first C1 families.
With N = real, identity, surface membership and the last two fields have
exactly the types consumed by SurfaceLineMassTransfer. Only BASE total
family surjectivity is assumed. The neighborhood strict submersions are
derived, and the maps are globally measurable by the constructed extension. -/
theorem exists_transverse_intersection_coordinates
    (Φ : A×M → X) (γ : B×N → X)
    (a0 : A) (b0 : B) (m0 : M) (n0 : N)
    (heq : Φ (a0,m0)=γ (b0,n0))
    (hΦ : ContDiffAt ℝ 1 Φ (a0,m0)) (hγ : ContDiffAt ℝ 1 γ (b0,n0))
    (hΦsurj : Function.Surjective (fderiv ℝ Φ (a0,m0)))
    (hγsurj : Function.Surjective (fderiv ℝ γ (b0,n0)))
    (T : (M×N) ≃L[ℝ] X)
    (hT : ∀u v,T (u,v)=
      fderiv ℝ Φ (a0,m0) (0,u)-fderiv ℝ γ (b0,n0) (0,v))
    (VM : Set M) (VN : Set N) (hVM : IsOpen VM) (hVN : IsOpen VN)
    (hm0 : m0∈VM) (hn0 : n0∈VN) :
    ∃ (UA : Set A) (UB : Set B) (UM : Set M) (UN : Set N)
      (ψ : A×B → M) (τ : A×B → N),
      IsOpen UA ∧ IsOpen UB ∧ IsOpen UM ∧ IsOpen UN ∧
        a0∈UA ∧ b0∈UB ∧ m0∈UM ∧ n0∈UN ∧ UM⊆VM ∧ UN⊆VN ∧
        Measurable ψ ∧ Measurable τ ∧ ψ (a0,b0)=m0 ∧ τ (a0,b0)=n0 ∧
        (∀q∈UA×ˢUB,ContDiffAt ℝ 1 ψ q ∧ ContDiffAt ℝ 1 τ q) ∧
        (∀a∈UA,∀b∈UB,Φ (a,ψ (a,b))=γ (b,τ (a,b))) ∧
        (∀a∈UA,∀b∈UB,ψ (a,b)∈UM) ∧
        (∀a∈UA,∀b∈UB,τ (a,b)∈UN) ∧
        (∀a∈UA,∀b∈UB,∃D : B→L[ℝ] M,
          HasStrictFDerivAt (fun y => ψ (a,y)) D b ∧ D.range=⊤) ∧
        (∀b∈UB,∀a∈UA,∃D : A→L[ℝ] N,
          HasStrictFDerivAt (fun x => τ (x,b)) D a ∧ D.range=⊤) ∧
        (∀a∈UA,∀b∈UB,∀m∈UM,∀n∈UN,
          Φ (a,m)=γ (b,n) ↔ (m,n)=(ψ (a,b),τ (a,b))) := by
  classical
  let DΦ := fderiv ℝ Φ (a0,m0)
  let Dγ := fderiv ℝ γ (b0,n0)
  let P : M→L[ℝ] X := DΦ.comp (ContinuousLinearMap.inr ℝ A M)
  let Q : A→L[ℝ] X := DΦ.comp (ContinuousLinearMap.inl ℝ A M)
  let R : N→L[ℝ] X := Dγ.comp (ContinuousLinearMap.inr ℝ B N)
  let S : B→L[ℝ] X := Dγ.comp (ContinuousLinearMap.inl ℝ B N)
  let C : A×B →L[ℝ] X := Q.coprod (-S)
  let D : (A×B)×(M×N) →L[ℝ] X := C.coprod (T : M×N →L[ℝ] X)
  let F : (A×B)×(M×N) → X :=
    fun z => Φ (z.1.1,z.2.1)-γ (z.1.2,z.2.2)
  let z0 : (A×B)×(M×N) := ((a0,b0),(m0,n0))
  have hF0 : F z0=0 := sub_eq_zero.mpr heq
  have hF : ContDiffAt ℝ 1 F z0 := by
    exact (hΦ.comp z0 (by fun_prop)).sub (hγ.comp z0 (by fun_prop))
  let iΦ : (A×B)×(M×N) →L[ℝ] A×M :=
    ((ContinuousLinearMap.fst ℝ A B).comp
      (ContinuousLinearMap.fst ℝ (A×B) (M×N))).prod
        ((ContinuousLinearMap.fst ℝ M N).comp
          (ContinuousLinearMap.snd ℝ (A×B) (M×N)))
  let iγ : (A×B)×(M×N) →L[ℝ] B×N :=
    ((ContinuousLinearMap.snd ℝ A B).comp
      (ContinuousLinearMap.fst ℝ (A×B) (M×N))).prod
        ((ContinuousLinearMap.snd ℝ M N).comp
          (ContinuousLinearMap.snd ℝ (A×B) (M×N)))
  have hdΦ : HasStrictFDerivAt (fun z => Φ (iΦ z)) (DΦ.comp iΦ) z0 :=
    (hΦ.hasStrictFDerivAt_fderiv (by norm_num)).comp z0 iΦ.hasStrictFDerivAt
  have hdγ : HasStrictFDerivAt (fun z => γ (iγ z)) (Dγ.comp iγ) z0 :=
    (hγ.hasStrictFDerivAt_fderiv (by norm_num)).comp z0 iγ.hasStrictFDerivAt
  have hDEq : DΦ.comp iΦ-Dγ.comp iγ=D := by
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨⟨a,b⟩,⟨m,n⟩⟩
    simp [D,C,iΦ,iγ]
    simp only [←sub_eq_add_neg]
    change DΦ (a,m)-Dγ (b,n)=(Q a-S b)+T (m,n)
    rw [hT]
    have hp := DΦ.comp_inl_add_comp_inr (a,m)
    have hg := Dγ.comp_inl_add_comp_inr (b,n)
    change Q a+P m=DΦ (a,m) at hp
    change S b+R n=Dγ (b,n) at hg
    change DΦ (a,m)-Dγ (b,n)=(Q a-S b)+(P m-R n)
    rw [←hp,←hg]
    abel
  have hdF : HasStrictFDerivAt F D z0 := by
    rw [←hDEq]
    exact hdΦ.sub hdγ
  have hDF : fderiv ℝ F z0=D := hdF.hasFDerivAt.fderiv
  have hInv : (fderiv ℝ F z0 ∘L
      ContinuousLinearMap.inr ℝ (A×B) (M×N)).IsInvertible := by
    rw [hDF]
    simpa only [D,ContinuousLinearMap.coprod_comp_inr] using
      (ContinuousLinearMap.isInvertible_equiv (f := T))
  let H : A×B → M×N := hF.implicitFunction (by norm_num) hInv
  have hH0 : H (a0,b0)=(m0,n0) :=
    hF.implicitFunction_apply_self (by norm_num) hInv
  have hH : ContDiffAt ℝ 1 H (a0,b0) :=
    hF.contDiffAt_implicitFunction (by norm_num) hInv
  have hdH : HasStrictFDerivAt H
      ((-(T.symm : X→L[ℝ] M×N)).comp C) (a0,b0) := by
    have hh := hF.hasStrictFDerivAt_implicitFunction (by norm_num) hInv
    simpa only [H,hDF,D,ContinuousLinearMap.coprod_comp_inr,
      ContinuousLinearMap.coprod_comp_inl,ContinuousLinearMap.inverse_equiv,
      ContinuousLinearMap.neg_comp,z0] using hh
  have hDH : fderiv ℝ H (a0,b0)=
      (-(T.symm : X→L[ℝ] M×N)).comp C := hdH.hasFDerivAt.fderiv
  have hTblock : ∀u v,T (u,v)=P u-R v := hT
  have hγfamily : Function.Surjective (fun z : N×B => R z.1+S z.2) := by
    intro x
    obtain ⟨⟨b,n⟩,hx⟩ := hγsurj x
    refine ⟨(n,b),?_⟩
    change Dγ (0,n)+Dγ (b,0)=x
    rw [←map_add]
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using hx
  have hΦfamily : Function.Surjective (fun z : M×A => P z.1+Q z.2) := by
    intro x
    obtain ⟨⟨a,m⟩,hx⟩ := hΦsurj x
    refine ⟨(m,a),?_⟩
    change DΦ (0,m)+DΦ (a,0)=x
    rw [←map_add]
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using hx
  have hfirst : Function.Surjective (firstParameterDerivative H (a0,b0)) := by
    have hh := TransverseFamiliesLinear.first_projection_surjective
      T P R S hTblock hγfamily
    intro m
    obtain ⟨b,hb⟩ := hh m
    refine ⟨b,?_⟩
    simpa [firstParameterDerivative,hDH,C] using hb
  have hsecond : Function.Surjective (secondParameterDerivative H (a0,b0)) := by
    have hh := TransverseFamiliesLinear.second_projection_surjective
      T P R Q hTblock hΦfamily
    intro n
    obtain ⟨a,ha⟩ := hh n
    refine ⟨a,?_⟩
    simpa [secondParameterDerivative,hDH,C] using ha
  have hgraph : ∀ᶠ z : (A×B)×(M×N) in 𝓝 z0,
      F z=F z0 ↔ H z.1=z.2 :=
    hF.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv
  obtain ⟨O,hOG,hOo,hzO⟩ := mem_nhds_iff.mp hgraph
  obtain ⟨WP,WZ,hWPo,hWZo,hqWP,hrWZ,hprod⟩ :=
    isOpen_prod_iff.mp hOo (a0,b0) (m0,n0) hzO
  obtain ⟨UM,UN,hUM,hUN,hmUM,hnUN,hsmall⟩ :=
    isOpen_prod_iff.mp (hWZo.inter (hVM.prod hVN)) m0 n0 ⟨hrWZ,hm0,hn0⟩
  have hUMsub : UM⊆VM := fun m hm =>
    (hsmall (show (m,n0)∈UM×ˢUN from ⟨hm,hnUN⟩)).2.1
  have hUNsub : UN⊆VN := fun n hn =>
    (hsmall (show (m0,n)∈UM×ˢUN from ⟨hmUM,hn⟩)).2.2
  obtain ⟨UA,UB,ψ,τ,hUA,hUB,haUA,hbUB,hparam,hψ,hτ,hsame,hcd,
      hψmem,hτmem,hψsub,hτsub⟩ :=
    exists_measurable_partial_chart H a0 b0 hH hfirst hsecond WP
      (hWPo.mem_nhds hqWP) UM UN hUM hUN
      (by rw [hH0];exact hmUM) (by rw [hH0];exact hnUN)
  have hpair (a : A) (ha : a∈UA) (b : B) (hb : b∈UB) :
      H (a,b)=(ψ (a,b),τ (a,b)) :=
    Prod.ext (hsame (a,b) ⟨ha,hb⟩).1.symm (hsame (a,b) ⟨ha,hb⟩).2.symm
  have hlocal (a : A) (ha : a∈UA) (b : B) (hb : b∈UB)
      (m : M) (hm : m∈UM) (n : N) (hn : n∈UN) :
      F ((a,b),(m,n))=F z0 ↔ H (a,b)=(m,n) :=
    hOG (hprod ⟨hparam ⟨ha,hb⟩,(hsmall ⟨hm,hn⟩).1⟩)
  have hidentity (a : A) (ha : a∈UA) (b : B) (hb : b∈UB) :
      Φ (a,ψ (a,b))=γ (b,τ (a,b)) := by
    have hh := (hlocal a ha b hb (ψ (a,b)) (hψmem a ha b hb)
      (τ (a,b)) (hτmem a ha b hb)).mpr (hpair a ha b hb)
    rw [hF0] at hh
    exact sub_eq_zero.mp hh
  have hψ0 : ψ (a0,b0)=m0 := by
    rw [(hsame (a0,b0) ⟨haUA,hbUB⟩).1,hH0]
  have hτ0 : τ (a0,b0)=n0 := by
    rw [(hsame (a0,b0) ⟨haUA,hbUB⟩).2,hH0]
  refine ⟨UA,UB,UM,UN,ψ,τ,hUA,hUB,hUM,hUN,haUA,hbUB,hmUM,hnUN,
    hUMsub,hUNsub,hψ,hτ,hψ0,hτ0,hcd,hidentity,hψmem,hτmem,hψsub,hτsub,?_⟩
  intro a ha b hb m hm n hn
  calc
    Φ (a,m)=γ (b,n) ↔ F ((a,b),(m,n))=F z0 := by
      rw [hF0]
      exact sub_eq_zero.symm
    _ ↔ H (a,b)=(m,n) := hlocal a ha b hb m hm n hn
    _ ↔ (m,n)=(ψ (a,b),τ (a,b)) := by
      rw [hpair a ha b hb]
      exact eq_comm

end Families
end
end RicciVerification.TransverseFamiliesIntersection

#print axioms RicciVerification.TransverseFamiliesIntersection.eventually_surjective
#print axioms RicciVerification.TransverseFamiliesIntersection.firstParameterDerivative
#print axioms RicciVerification.TransverseFamiliesIntersection.secondParameterDerivative
#print axioms RicciVerification.TransverseFamiliesIntersection.eventually_partial_submersions
#print axioms RicciVerification.TransverseFamiliesIntersection.exists_measurable_partial_chart
#print axioms RicciVerification.TransverseFamiliesIntersection.exists_transverse_intersection_coordinates
