module

public import RicciVerification.TransverseFamiliesIntersection
public import RicciVerification.SurfaceLineMassTransfer
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.NormNum

/-! Localized positive line mass from an actual supported surface family.

Primary Codex AI authored this assembly of the separately attributed
TransverseFamiliesIntersection and SurfaceLineMassTransfer suppliers.
The former constructs the intersection maps and BOTH strict slice
submersions from one transverse equivalence and two total family ranks.
The latter proves the two null pullbacks and the Fubini mass argument.
Their authorship and canonical reuse notices remain in their source files.

Here the parameter base belongs to the support of the restricted ACTUAL
positive surface family. Every open spatial neighborhood of the actual
intersection is paid for by shrinking BOTH surface parameters and the
surface-coordinate window. Restricting the family to that open parameter
neighborhood retains positive measure by support. Its surfaces have null
opposite-phase error on the smaller window, so almost every nearby line
has positive phase mass INSIDE the requested spatial neighborhood.

No line-mass conclusion, null-pullback principle, constructed intersection
map, ambient phase coverage or convexity is a hypothesis. Measurability of
the original families, the displayed C1 and rank/transversality conditions,
measurability of E, the supported parameter and the actual surface error
are explicit inputs. This is the localized measure/geometric component of
Cheeger--Kleiner, arXiv:0907.3295v2, Lemma 5.7; instantiation on the actual
Heisenberg incidence family is a separate theorem. It is not a complete
classification or the Naor--Young estimate.

Canonical support and restriction APIs retain the pinned Mathlib original
Apache 2.0 notices, including Jon Bannon, Jireh Loreaux, Johannes Hoelzl,
Mario Carneiro and the original contributors. Topological neighborhood and
product APIs retain their original Mathlib attribution. This source has
not received human review; AI reviews are recorded separately.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.LocalizedSurfaceLineMass
noncomputable section
variable {P Q M X : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The line witnesses are localized in ANY open neighborhood of the actual
intersection, with positive surface parameters derived from support. -/
theorem exists_open_positive_local_line_mass
    (μP : Measure P) (μQ : Measure Q) (μM : Measure M)
    [IsAddHaarMeasure μP] [IsAddHaarMeasure μQ] [IsAddHaarMeasure μM]
    [SFinite μP] [SFinite μQ]
    (Φ : P×M→X) (γ : Q×ℝ→X) (hΦm : Measurable Φ) (hγm : Measurable γ)
    (a0 : P) (b0 : Q) (m0 : M) (n0 : ℝ)
    (heq : Φ (a0,m0)=γ (b0,n0))
    (hΦ : ContDiffAt ℝ 1 Φ (a0,m0)) (hγ : ContDiffAt ℝ 1 γ (b0,n0))
    (hΦsurj : Function.Surjective (fderiv ℝ Φ (a0,m0)))
    (hγsurj : Function.Surjective (fderiv ℝ γ (b0,n0)))
    (T : (M×ℝ) ≃L[ℝ] X)
    (hT : ∀u v,T (u,v)=
      fderiv ℝ Φ (a0,m0) (0,u)-fderiv ℝ γ (b0,n0) (0,v))
    (A : Set P) (hA : MeasurableSet A) (ha : a0∈(μP.restrict A).support)
    (V : Set M) (hVo : IsOpen V) (hm : m0∈V)
    (E : Set X) (hE : MeasurableSet E)
    (hsurface : ∀a∈A,μM (V\{m : M | Φ (a,m)∈E})=0)
    (O : Set X) (hOo : IsOpen O) (hqO : Φ (a0,m0)∈O) :
    ∃UB : Set Q,IsOpen UB ∧ b0∈UB ∧
      ∀ᵐ b ∂(μQ.restrict UB),
        0<(volume : Measure ℝ) {t : ℝ | γ (b,t)∈E∩O} := by
  have hpre : Φ ⁻¹' O∈𝓝 (a0,m0) :=
    hΦ.continuousAt.preimage_mem_nhds (hOo.mem_nhds hqO)
  obtain ⟨W,hWsub,hWo,hw⟩ := mem_nhds_iff.mp hpre
  obtain ⟨UA0,VM0,hUA0,hVM0,haUA0,hmVM0,hprod⟩ :=
    isOpen_prod_iff.mp hWo a0 m0 hw
  have hmap (a : P) (ha' : a∈UA0) (m : M) (hm' : m∈VM0) :
      Φ (a,m)∈O := hWsub (hprod ⟨ha',hm'⟩)
  obtain ⟨UA,UB,UM,UN,ψ,τ,hUA,hUB,hUM,hUN,haUA,hbUB,hmUM,hnUN,
      hUMsub,hUNsub,hψ,hτ,hψ0,hτ0,hcd,hidentity,hψmem,hτmem,hψsub,hτsub,hunique⟩ :=
    TransverseFamiliesIntersection.exists_transverse_intersection_coordinates
      Φ γ a0 b0 m0 n0 heq hΦ hγ hΦsurj hγsurj T hT
      (V∩VM0) Set.univ (hVo.inter hVM0) isOpen_univ ⟨hm,hmVM0⟩ (mem_univ n0)
  let A' : Set P := A∩(UA∩UA0)
  have hA'm : MeasurableSet A' := hA.inter (hUA.inter hUA0).measurableSet
  have hA'pos : 0<μP A' := by
    have hh := (Measure.mem_support_iff_forall (μ:=μP.restrict A) a0).mp ha
      (UA∩UA0) ((hUA.inter hUA0).mem_nhds ⟨haUA,haUA0⟩)
    rw [Measure.restrict_apply (hUA.inter hUA0).measurableSet] at hh
    change 0<μP (A∩(UA∩UA0))
    simpa only [inter_comm] using hh
  have hsurface' (a : P) (ha' : a∈A') :
      μM (UM\{m : M | Φ (a,m)∈E∩O})=0 := by
    apply measure_mono_null ?_ (hsurface a ha'.1)
    intro m hm'
    refine ⟨(hUMsub hm'.1).1,?_⟩
    intro hEm
    exact hm'.2 ⟨hEm,hmap a ha'.2.2 m (hUMsub hm'.1).2⟩
  refine ⟨UB,hUB,hbUB,?_⟩
  exact SurfaceLineMassTransfer.positive_line_mass_of_surface_family
    μP μQ μM A' UB UM (E∩O) hA'm hUB.measurableSet hUM.measurableSet
    (hE.inter hOo.measurableSet) hA'pos Φ ψ τ γ hΦm hψ hτ hγm
    (fun a ha' b hb => hidentity a ha'.2.1 b hb)
    (fun a ha' b hb => hψmem a ha'.2.1 b hb) hsurface'
    (fun a ha' b hb => hψsub a ha'.2.1 b hb)
    (fun b hb a ha' => hτsub b hb a ha'.2.1)

end
end RicciVerification.LocalizedSurfaceLineMass

#print axioms RicciVerification.LocalizedSurfaceLineMass.exists_open_positive_local_line_mass
