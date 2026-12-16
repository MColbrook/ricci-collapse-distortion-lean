module

public import RicciVerification.HeisenbergGoodScaleMonotoneLimit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-! Varying actual cuts, vanishing charges, and uniform finite halfspace tests.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these
bodies and is excluded from independent review. The owned global compactness,
floor-time/DCT, real-direction, source-prefix, translated-cut, filled-cell
and charge suppliers retain their separately recorded primary/source_inventory/
mathematical_review provenance. No Lean, native check, SSH, native log, kernel
or Comparator was run by this draft author.

The existing proved global compactness theorem ALREADY accepts arbitrary
varying global finite cuts A_j. SupportingCompactness.Challenge states the
same interface but has a deliberate target hole; it is inspected, NOT imported
or used here. This module uses the actual owned compactness proof.

The first assembly selects ONE StrictMono subsequence and ONE global measurable
indicator before every fixed direction/box/time. Actual normalized weighted
charges are composed with that cofinal subsequence; the existing floor-time
and real-direction theorems then give ALL real-direction ordered-time zero
defects. No one fixed cut, parent crossing or good-center schedule is required.

The main finite-test theorem derives uniformity by contradiction. For fixed
B, inner H and epsilon>0, ONE n is selected BEFORE every finite A and radius r.
It fixes the actual finite direction set prefixDirections n, threshold
prefixEta n=1/(n+1)^2, outer multiplier n+1 and minimum radius n+1. Tests use
ALL actual global next-crossing/run scales in the existing normalized weighted
charge, not a clipped cut, altered orbit or ideal-cell substitute.
A failing sequence has growing radii/horizons/prefixes; the finite tests derive
every required fixed charge limit. Actual compactness and the explicit
classifier then contradict its persistent inner-box approximation error.

The classifier is an EXPLICIT auxiliary input: every measurable all-zero-defect
cut is AE a member of a specified model family. The symmetric-halfspace family
includes empty/full cuts and actual nonzero continuous-linear inequalities
after toSymmetric. No multidimensional classifier is postulated as an axiom
or silently derived here. A later proved H5 classifier can instantiate it.

Actual LEFT recentering retains the original four regularity clauses and the
original global run scales through the checked translation identities.
The final local-scale form starts from the ORIGINAL SourceRegularThrough
A B (14*R), and requires (n+1)*rho<=14*R. It does not replace that original
14R obligation by an independently assumed larger L*R horizon.

This is finite testing/halfspace approximation, conditional only on the named
classifier. It proves no bad-profile preservation, nontriviality, simultaneous
control of all bad cubes, corona or NY endpoint. No global integrability of a
limit indicator is assumed. All boxes and measures are the actual finite-Pi/
ordinary-product coordinate boxes and product Lebesgue volume.
Canonical choice, finite prefixes, StrictMono cofinality, squeeze limits,
AE integral congruence, scalar/product topology and natural arithmetic retain
their pinned Lean/Mathlib Apache 2.0 notices and original contributors.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology Pointwise BigOperators
namespace RicciVerification.HeisenbergFiniteChargeApproximation
noncomputable section
open Lattice L1Perimeter L1CountableGoodScale L1MacroscopicChargeBands
open L1AnchoredChargeLimit HeisenbergGoodScaleMonotoneLimit
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergGlobalCutCompactness
open HeisenbergDirectionDefectContinuity HeisenbergRealDirectionDefects
open HeisenbergSymmetricCoordinates
attribute [local instance] Classical.propDecidable

def localCutError (H : ℕ) (r : ℝ) (A : Finset (Point 2))
    (S : Set (CoordinateSpace 2)) : ℝ :=
  ∫x in coordinateBox 2 H,
    ‖scaledCutFunction r A x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume

def ZeroBoxDefects (E : Set (CoordinateSpace 2)) : Prop :=
  ∀(H : ℕ)(v : HorizontalSpace 2)(t : ℝ×(ℝ×ℝ)),
    t.1<t.2.1 → t.2.1<t.2.2 →
      horizontalDefectIntegral
        (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))) H v t=0

/-- Explicit auxiliary classification input, not a new axiom. -/
def ClassifiesZeroBoxDefects (models : Set (Set (CoordinateSpace 2))) : Prop :=
  ∀E : Set (CoordinateSpace 2),MeasurableSet E → ZeroBoxDefects E →
    ∃S : Set (CoordinateSpace 2),S∈models ∧ E =ᵐ[(volume : Measure (CoordinateSpace 2))] S

def symmetricHalfspaceModels : Set (Set (CoordinateSpace 2)) :=
  {S | S=∅ ∨ S=univ ∨
    ∃(f : CoordinateSpace 2→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
      S={x : CoordinateSpace 2 | c<f (toSymmetric x)}}

theorem measurableSet_of_mem_symmetricHalfspaceModels
    {S : Set (CoordinateSpace 2)} (hS : S∈symmetricHalfspaceModels) :
    MeasurableSet S := by
  rcases hS with h|h|⟨f,c,_hf,rfl⟩
  · rw [h]
    exact MeasurableSet.empty
  · rw [h]
    exact MeasurableSet.univ
  · exact (isOpen_lt continuous_const
      (f.continuous.comp (contDiff_toSymmetric 2).continuous)).measurableSet

def normalizedCharge (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) : ℝ :=
  macroscopicWeightedCharge A g hg H M r/(r : ℝ)^6

theorem normalizedCharge_nonneg (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) :
    0≤normalizedCharge A g hg H M r := by
  unfold normalizedCharge
  rw [macroscopicWeightedCharge_eq_natCast]
  positivity

/-- Only actual finite-cost projected generators are requested. Balanced steps
have such a cost by the already proved actual word representation. -/
def ChargesVanish (A : ℕ→Finset (Point 2)) (r : ℕ→ℕ) : Prop :=
  ∀(g : Point 2)(hg : g.x≠0 ∨ g.y≠0)(d : ℕ),g∈wordBall 2 d →
    ∀H M : ℕ,1≤M →
      Tendsto (fun j => normalizedCharge (A j) g hg H M (r j)) atTop (𝓝 0)

def PrefixChargeTests (n : ℕ) (A : Finset (Point 2)) (r : ℕ) : Prop :=
  ∀(g : Point 2)(hg : g∈prefixDirections n)
    (H : ℕ),H≤n+1 → ∀M : ℕ,1≤M → M≤n+1 →
      normalizedCharge A g (prefixDirections_proj n g hg) H M r≤prefixEta n

def AnchoredPrefixChargeTests (n : ℕ) (A : Finset (Point 2))
    (a : Point 2) (r : ℕ) : Prop :=
  ∀(g : Point 2)(hg : g∈prefixDirections n)
    (H : ℕ),H≤n+1 → ∀M : ℕ,1≤M → M≤n+1 →
      anchoredWeightedCharge A g (prefixDirections_proj n g hg) a H M r/
        (r : ℝ)^6≤prefixEta n

/-- This uses the exact translated WHOLE-cut run-scale identity. -/
theorem recentered_prefix_tests (n : ℕ) (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    PrefixChargeTests n (a⁻¹ • A) r ↔ AnchoredPrefixChargeTests n A a r := by
  unfold PrefixChargeTests AnchoredPrefixChargeTests normalizedCharge
  simp only [recentered_weighted_charge]

theorem charges_tendsto_zero_of_prefix_tests
    (A : ℕ→Finset (Point 2)) (r : ℕ→ℕ)
    (htests : ∀j,PrefixChargeTests j (A j) (r j)) :
    ChargesVanish A r := by
  intro g hg d hword H M hM
  have hupper :
      ∀ᶠ j : ℕ in atTop,normalizedCharge (A j) g hg H M (r j)≤prefixEta j := by
    filter_upwards [eventually_mem_prefixDirections g hg d hword,
      eventually_ge_atTop H,eventually_ge_atTop M] with j hgj hHj hMj
    exact htests j g hgj H (by omega) M hM (by omega)
  have hlower :
      ∀ᶠ j : ℕ in atTop,(0 : ℝ)≤normalizedCharge (A j) g hg H M (r j) :=
    Filter.Eventually.of_forall (fun j => normalizedCharge_nonneg (A j) g hg H M (r j))
  exact squeeze_zero' hlower hupper prefixEta_tendsto_zero

/-- Arbitrary varying ACTUAL cuts, expanding natural radii and horizons.
ONE subsequence and measurable cut precede all real directions and times. -/
theorem varying_regular_cuts_monotone_subsequence
    (A : ℕ→Finset (Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j)
    (hcharges : ChargesVanish A r) :
    ∃phi : ℕ→ℕ,StrictMono phi ∧
      ∃E : Set (CoordinateSpace 2),MeasurableSet E ∧
        (∀H : ℕ,IntegrableOn (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
          (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2))) ∧
        (∀H : ℕ,Tendsto
          (fun j => localCutError H (r (phi j) : ℝ) (A (phi j)) E) atTop (𝓝 0)) ∧
        ZeroBoxDefects E := by
  obtain ⟨phi,hphi,E,hE,hInt,hconv⟩ :=
    regularCut_exists_global_indicator_subsequence A r N hr hrtop B hreg hcapacity
  have hrSub : Tendsto (fun j => r (phi j)) atTop atTop :=
    hrtop.comp hphi.tendsto_atTop
  have hbalanced :
      ∀(u v : Fin 2→ℤ)
        (hg : (balancedStep u v).x≠0 ∨ (balancedStep u v).y≠0)
        (H M : ℕ),1≤M →
          Tendsto (fun j => macroscopicWeightedCharge (A (phi j))
            (balancedStep u v) hg H M (r (phi j))/(r (phi j) : ℝ)^6)
            atTop (𝓝 0) := by
    intro u v hg H M hM
    obtain ⟨d,hword⟩ := balancedStep_has_word_cost u v
    exact (hcharges (balancedStep u v) hg d hword H M hM).comp hphi.tendsto_atTop
  have hzero : ZeroBoxDefects E :=
    all_real_defect_zero_of_charge
      (fun j => A (phi j)) (fun j => r (phi j)) (fun j => hr (phi j)) hrSub
      E hE hconv hbalanced
  exact ⟨phi,hphi,E,hE,hInt,hconv,hzero⟩

theorem localCutError_congr_ae (H : ℕ) (r : ℝ) (A : Finset (Point 2))
    {E S : Set (CoordinateSpace 2)}
    (hES : E =ᵐ[(volume : Measure (CoordinateSpace 2))] S) :
    localCutError H r A E=localCutError H r A S := by
  unfold localCutError
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hES] with x hx
  simp only [Set.indicator_apply]
  rw [hx]


/-- Uniform finite tests chosen BEFORE every cut and radius. n determines the
finite direction prefix, positive threshold, outer horizon and minimum radius.
The auxiliary classifier is explicit; finite-model approximation is DERIVED. -/
theorem exists_uniform_finite_model_test
    (models : Set (Set (CoordinateSpace 2)))
    (hclass : ClassifiesZeroBoxDefects models)
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → PrefixChargeTests n A r →
        ∃S : Set (CoordinateSpace 2),S∈models ∧
          localCutError H (r : ℝ) A S<epsilon := by
  classical
  by_contra hfail
  push_neg at hfail
  choose A r hr hreg htests hbad using hfail
  let N : ℕ→ℕ := fun j => (j+1)*r j
  have hrpos (j : ℕ) : 1≤r j := by
    have hj := hr j
    omega
  have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hrtop : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr hshift
  have hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j := by
    intro L
    filter_upwards [eventually_ge_atTop L] with j hj
    dsimp only [N]
    exact Nat.mul_le_mul_right (r j) (by omega : L≤j+1)
  have hcharges : ChargesVanish A r :=
    charges_tendsto_zero_of_prefix_tests A r htests
  obtain ⟨phi,hphi,E,hE,_hInt,hconv,hzero⟩ :=
    varying_regular_cuts_monotone_subsequence A r N hrpos hrtop B hreg hcapacity hcharges
  obtain ⟨S,hS,hES⟩ := hclass E hE hzero
  have hconvS :
      Tendsto (fun j => localCutError H (r (phi j) : ℝ) (A (phi j)) S)
        atTop (𝓝 0) := by
    have heq :
        (fun j => localCutError H (r (phi j) : ℝ) (A (phi j)) S)=
          (fun j => localCutError H (r (phi j) : ℝ) (A (phi j)) E) := by
      funext j
      exact (localCutError_congr_ae H (r (phi j) : ℝ) (A (phi j)) hES).symm
    rw [heq]
    exact hconv H
  have hsmall : ∀ᶠ j : ℕ in atTop,
      localCutError H (r (phi j) : ℝ) (A (phi j)) S<epsilon :=
    hconvS.eventually (Iio_mem_nhds hepsilon)
  obtain ⟨j,hj⟩ := hsmall.exists
  exact (not_lt_of_ge (hbad (phi j) S hS)) hj

/-- The SAME test is uniform before the lattice center as well. Original
global charges at a are identified with the genuinely recentered WHOLE cut. -/
theorem exists_uniform_finite_recentered_model_test
    (models : Set (Set (CoordinateSpace 2)))
    (hclass : ClassifiesZeroBoxDefects models)
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → AnchoredPrefixChargeTests n A a r →
        ∃S : Set (CoordinateSpace 2),S∈models ∧
          localCutError H (r : ℝ) (a⁻¹ • A) S<epsilon := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_model_test models hclass B H epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a r hr hreg htests
  apply hn (a⁻¹ • A) r hr
  · exact L1RegularCutTranslations.sourceRegularThrough_left_smul
      A a⁻¹ B ((n+1)*r) hreg
  · exact (recentered_prefix_tests n A a r).mpr htests

/-- Conditional only on the explicitly named H5 zero-defect classifier.
The empty/full alternatives are retained and no nontriviality is assumed. -/
theorem exists_uniform_finite_halfspace_test
    (hclass : ClassifiesZeroBoxDefects symmetricHalfspaceModels)
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → AnchoredPrefixChargeTests n A a r →
        ∃S : Set (CoordinateSpace 2),S∈symmetricHalfspaceModels ∧
          localCutError H (r : ℝ) (a⁻¹ • A) S<epsilon :=
  exists_uniform_finite_recentered_model_test
    symmetricHalfspaceModels hclass B H epsilon hepsilon

/-- Preserve the original 14*R horizon: the larger finite-test multiplier
is used ONLY at a smaller local rho with (n+1)*rho<=14*R. This does not
choose a good rho/center or preserve any bad vertical profile. -/
theorem exists_fourteenR_local_halfspace_test
    (hclass : ClassifiesZeroBoxDefects symmetricHalfspaceModels)
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(R rho : ℕ),
      n+1≤rho → (n+1)*rho≤14*R → SourceRegularThrough A B (14*R) →
      AnchoredPrefixChargeTests n A a rho →
        ∃S : Set (CoordinateSpace 2),S∈symmetricHalfspaceModels ∧
          localCutError H (rho : ℝ) (a⁻¹ • A) S<epsilon := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_halfspace_test hclass B H epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a R rho hrho hwindow hreg htests
  exact hn A a rho hrho (sourceRegularThrough_mono hreg hwindow) htests

end
end RicciVerification.HeisenbergFiniteChargeApproximation
end


#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.localCutError
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.ZeroBoxDefects
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.ClassifiesZeroBoxDefects
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.symmetricHalfspaceModels
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.measurableSet_of_mem_symmetricHalfspaceModels
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.normalizedCharge
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.normalizedCharge_nonneg
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.ChargesVanish
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.PrefixChargeTests
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.AnchoredPrefixChargeTests
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.recentered_prefix_tests
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.charges_tendsto_zero_of_prefix_tests
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.varying_regular_cuts_monotone_subsequence
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.localCutError_congr_ae
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.exists_uniform_finite_model_test
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.exists_uniform_finite_recentered_model_test
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.exists_uniform_finite_halfspace_test
#print axioms RicciVerification.HeisenbergFiniteChargeApproximation.exists_fourteenR_local_halfspace_test
