module

public import RicciVerification.SubmersionNullPreimage
public import Mathlib.MeasureTheory.Measure.Prod

/-! The measure argument for a transverse surface/line family.

Primary Codex AI authored this general lemma. Two ACTUAL strict-submersion
hypotheses on the intersection-coordinate maps are retained explicitly.
The derived SubmersionNullPreimage theorem pays both null pullbacks. Fubini
then converts a positive family of phase-full surfaces into positive mass
on almost every target line. No line-mass or null-transfer conclusion is
assumed. The source/target geometric intersection charts and their strict
submersion properties must still be constructed in the intended application.

This supplies the measure component of Cheeger--Kleiner, arXiv:0907.3295v2,
Lemma 5.7. It is not the construction of an admissible Heisenberg family,
phase coverage, a classification theorem, or the Naor--Young bound.
Canonical product/Fubini/restriction/AE APIs retain the original pinned
Mathlib Apache 2.0 attribution, including Floris van Doorn, Johannes Hoelzl
and Mario Carneiro; the imported null-pullback proof retains its separate
Yury Kudryashov/Sebastien Gouezel reuse and primary AI provenance.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.SurfaceLineMassTransfer
noncomputable section
variable {P Q M X : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace X]

/-- A positive family of surfaces with null opposite-phase error forces
positive one-dimensional phase mass on almost every nearby line. The two
submersion hypotheses are structural intersection-map hypotheses. -/
theorem positive_line_mass_of_surface_family
    (μP : Measure P) (μQ : Measure Q) (μM : Measure M)
    [IsAddHaarMeasure μP] [IsAddHaarMeasure μQ] [IsAddHaarMeasure μM]
    [SFinite μP] [SFinite μQ]
    (A : Set P) (B : Set Q) (V : Set M) (E : Set X)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hV : MeasurableSet V) (hE : MeasurableSet E) (hpos : 0<μP A)
    (Φ : P×M→X) (ψ : P×Q→M) (τ : P×Q→ℝ) (γ : Q×ℝ→X)
    (hΦ : Measurable Φ) (hψ : Measurable ψ) (hτ : Measurable τ) (hγ : Measurable γ)
    (hident : ∀a∈A,∀b∈B,Φ (a,ψ (a,b))=γ (b,τ (a,b)))
    (hmem : ∀a∈A,∀b∈B,ψ (a,b)∈V)
    (hsurface : ∀a∈A,μM (V\{u : M | Φ (a,u)∈E})=0)
    (hψsub : ∀a∈A,∀b∈B,∃D : Q→L[ℝ] M,
      HasStrictFDerivAt (fun y => ψ (a,y)) D b ∧ D.range=⊤)
    (hτsub : ∀b∈B,∀a∈A,∃D : P→L[ℝ] ℝ,
      HasStrictFDerivAt (fun x => τ (x,b)) D a ∧ D.range=⊤) :
    ∀ᵐ b ∂(μQ.restrict B),0<(volume : Measure ℝ) {t : ℝ | γ (b,t)∈E} := by
  classical
  have hgoodMeas : MeasurableSet {z : P×Q | Φ (z.1,ψ z)∈E} :=
    hE.preimage (hΦ.comp (measurable_fst.prodMk hψ))
  have hrows : ∀ᵐ a ∂(μP.restrict A),∀ᵐ b ∂(μQ.restrict B),
      Φ (a,ψ (a,b))∈E := by
    apply (ae_restrict_iff' hA).mpr
    apply Filter.Eventually.of_forall
    intro a ha
    let N : Set M := V\{u : M | Φ (a,u)∈E}
    have hN : MeasurableSet N :=
      hV.diff (hE.preimage (hΦ.comp (measurable_const.prodMk measurable_id)))
    have hn : μQ (B∩(fun y => ψ (a,y)) ⁻¹' N)=0 :=
      SubmersionNullPreimage.null_pullback_of_strict_submersion μQ μM B
        (hψsub a ha) N hN (hsurface a ha)
    apply (ae_restrict_iff' hB).mpr
    apply ae_iff.mpr
    apply measure_mono_null ?_ hn
    intro b hb
    obtain ⟨hbB,hbE⟩ := not_imp.mp hb
    exact ⟨hbB,hmem a ha b hbB,hbE⟩
  have hcols : ∀ᵐ b ∂(μQ.restrict B),∀ᵐ a ∂(μP.restrict A),
      Φ (a,ψ (a,b))∈E := (Measure.ae_ae_comm hgoodMeas).mp hrows
  apply (ae_restrict_iff' hB).mpr
  have hcols' := (ae_restrict_iff' hB).mp hcols
  filter_upwards [hcols'] with b hb
  intro hbB
  by_contra hnotpos
  let L : Set ℝ := {t : ℝ | γ (b,t)∈E}
  have hL : MeasurableSet L :=
    hE.preimage (hγ.comp (measurable_const.prodMk measurable_id))
  have hLnull : (volume : Measure ℝ) L=0 :=
    le_antisymm (le_of_not_gt hnotpos) zero_le
  have hpull : μP (A∩(fun a => τ (a,b)) ⁻¹' L)=0 :=
    SubmersionNullPreimage.null_pullback_of_strict_submersion μP volume A
      (hτsub b hbB) L hL hLnull
  have hsuccess := (ae_restrict_iff' hA).mp (hb hbB)
  have heq : A=ᵐ[μP] A∩(fun a => τ (a,b)) ⁻¹' L := by
    filter_upwards [hsuccess] with a ha
    constructor
    · intro haA
      refine ⟨haA,?_⟩
      change γ (b,τ (a,b))∈E
      rw [←hident a haA b hbB]
      exact ha haA
    · exact And.left
  exact hpos.ne' ((measure_congr heq).trans hpull)

end
end RicciVerification.SurfaceLineMassTransfer

#print axioms RicciVerification.SurfaceLineMassTransfer.positive_line_mass_of_surface_family
