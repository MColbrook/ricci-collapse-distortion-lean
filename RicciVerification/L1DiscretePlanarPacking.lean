module

public import RicciVerification.HeisenbergDiscretePlanarApproximation
public import RicciVerification.HeisenbergZeroDefectClassification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Unconditional finite planar tests, their failed-center packing and bands.

Primary Codex AI assembly, excluded from independent review of these bodies.
The lean_reuse_review actual discrete planar approximation, source_inventory
H3/coset and mathematical_review compactness/sampling suppliers retain their
recorded provenance. The existing planar-band and charge-packing proofs and
canonical finite actions/sums retain their original licenses and attribution.

The actual proved H5 classifier removes the auxiliary classification premise
from discrete planar approximation. Empty/full alternatives are represented by
actual constant affine values, without a nontriviality assumption. All cuts
remain global for their original run scales. The original 14R horizon is used
only with the explicit smaller-local-radius guard.

Every eligible failed center in every stated boundary net is counted by the
actual multiscale charge budget. The finite vertical-band consequence keeps
its lower cutoff and precise epsilon^2*r^12/(L+1) error. In particular it does
NOT bound all fine vertical bands, construct a coherent stopping region or
intrinsic graph, or prove the NY critical vertical estimate. No missing
corona or regularity hypothesis is silently inserted or discarded.

Canonical finite-set actions, constants, nonnegative sums, powers, casts and
kernel arithmetic retain the pinned Mathlib Apache 2.0 notices and original
contributors. All cited owned proof bodies are reused through their theorems.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1DiscretePlanarPacking
noncomputable section
open Lattice L1Perimeter HeisenbergDiscretePlanarApproximation
open HeisenbergZeroDefectClassification HeisenbergFiniteChargeApproximation
open L1FiniteTestPacking L1CountableGoodScale L1MacroscopicChargePacking L1BoundaryNetMass
attribute [local instance] Classical.propDecidable

theorem constant_symmetricPlanarBoxCut (d : ℝ) (a : Point 2) (R : ℕ) :
    symmetricPlanarBoxCut (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) 0 d a R=
      if 0<d then a • integerBox 2 R else ∅ := by
  by_cases hd : 0<d <;> simp [symmetricPlanarBoxCut,symmetricAffineValue,hd]

theorem planarAlternative_coefficients (a : Point 2) (r : ℕ)
    (P : Finset (Point 2)) (hP : IsPlanarBoxAlternative a r P) :
    ∃(alpha beta : Fin 2→ℝ)(gamma d : ℝ),
      P=symmetricPlanarBoxCut alpha beta gamma d a (2*r) := by
  rcases hP with hEmpty | hFull | hPlane
  · refine ⟨fun _ => 0,fun _ => 0,0,-1,?_⟩
    rw [constant_symmetricPlanarBoxCut]
    norm_num only [show ¬((0 : ℝ)<(-1)) by norm_num,ite_false]
    exact hEmpty
  · refine ⟨fun _ => 0,fun _ => 0,0,1,?_⟩
    rw [constant_symmetricPlanarBoxCut]
    norm_num only [show (0 : ℝ)<1 by norm_num,ite_true]
    exact hFull
  · exact hPlane

def PlanarApproximationAt (epsilon : ℝ) (A : Finset (Point 2))
    (a : Point 2) (r : ℕ) : Prop :=
  ∃(alpha beta : Fin 2→ℝ)(gamma d : ℝ),
    (((A∆symmetricPlanarBoxCut alpha beta gamma d a (2*r))∩
      (a • integerBox 2 (2*r))).card : ℝ)<epsilon*(r : ℝ)^6

theorem exists_uniform_finite_planar_test
    (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → AnchoredPrefixChargeTests n A a r →
        PlanarApproximationAt epsilon A a r := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_discrete_planar_test
    classifies_symmetricHalfspaceModels B epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a r hr hreg htests
  obtain ⟨P,hP,he⟩ := hn A a r hr hreg htests
  obtain ⟨alpha,beta,gamma,d,hPeq⟩ := planarAlternative_coefficients a r P hP
  refine ⟨alpha,beta,gamma,d,?_⟩
  rw [hPeq] at he
  exact he

theorem exists_fourteenR_local_planar_test
    (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(R rho : ℕ),
      n+1≤rho → (n+1)*rho≤14*R → SourceRegularThrough A B (14*R) →
      AnchoredPrefixChargeTests n A a rho → PlanarApproximationAt epsilon A a rho := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_planar_test B epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a R rho hr hwindow hreg htests
  exact hn A a rho hr (sourceRegularThrough_mono hreg hwindow) htests

/-- Actual finite planar closeness controls only the displayed finite band. -/
theorem planar_test_vertical_band_le (epsilon : ℝ) (hepsilon : 0≤epsilon)
    (A : Finset (Point 2)) (a : Point 2) {r : ℕ} (hr : 1≤r)
    (happrox : PlanarApproximationAt epsilon A a r)
    (L K : ℕ) (hK : K≤r^2) :
    (∑k∈Ioc L K,
      (rightLocalCutPerimeter A (a • integerBox 2 r) (central 2 (k : ℤ)))^2/(k : ℝ)^2)≤
      3125000*(r : ℝ)^10+16*epsilon^2*(r : ℝ)^12/((L : ℝ)+1) := by
  obtain ⟨alpha,beta,gamma,d,he⟩ := happrox
  let e : ℝ := (((A∆symmetricPlanarBoxCut alpha beta gamma d a (2*r))∩
    (a • integerBox 2 (2*r))).card : ℝ)
  have hnonneg : 0≤e := Nat.cast_nonneg _
  have he' : e≤epsilon*(r : ℝ)^6 := he.le
  have hesq : e^2≤epsilon^2*(r : ℝ)^12 := by
    calc
      _≤(epsilon*(r : ℝ)^6)^2 := pow_le_pow_left₀ hnonneg he' 2
      _=_ := by ring
  have hb := planar_approximation_band_r10 A alpha beta gamma d a hr L K hK
  have herr : 16*e^2/((L : ℝ)+1)≤16*epsilon^2*(r : ℝ)^12/((L : ℝ)+1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hesq]
  exact hb.trans (add_le_add le_rfl herr)

def failedDiscretePlanarCenters (epsilon : ℝ) (A : Finset (Point 2))
    (k : ℕ) (S : Finset (Point 2)) : Finset (Point 2) :=
  S.filter (fun a => ¬PlanarApproximationAt epsilon A a (2^k))

/-- Quantifiers choose all constants BEFORE cuts, centers, horizons or levels.
The counted error is actual discrete disagreement, not continuum model error. -/
theorem exists_uniform_failed_discrete_planar_packing
    (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (K : Finset ℕ),SourceRegularThrough A B N → 1≤R →
      (∀k∈K,n+1≤2^k) → (∀k∈K,2^k≤rho) →
      prefixChargeHorizon n*rho≤N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N →
      prefixTopThreshold n*(∑k∈K,
        ((failedDiscretePlanarCenters epsilon A k (boundaryNet A parent R k)).card : ℝ)*
          (((2^k : ℕ) : ℝ)^5))≤
        ((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) L R rho := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_planar_test B epsilon hepsilon
  obtain ⟨L,hL⟩ := exists_prefix_charge_cutoff B n
  refine ⟨n,L,?_⟩
  intro A N parent R rho K hreg hR hmin hradii hcapacity houter
  have hsub (k : ℕ) (hk : k∈K) :
      failedDiscretePlanarCenters epsilon A k (boundaryNet A parent R k)⊆
        failedPrefixCenters n A k (boundaryNet A parent R k) := by
    intro a ha
    obtain ⟨haNet,hfail⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haNet,?_⟩
    intro htests
    apply hfail
    have hnC : n+1≤prefixChargeHorizon n := by unfold prefixChargeHorizon;omega
    have hwindow : (n+1)*2^k≤N :=
      (Nat.mul_le_mul_right (2^k) hnC).trans
        ((Nat.mul_le_mul_left (prefixChargeHorizon n) (hradii k hk)).trans hcapacity)
    exact hn A a (2^k) (hmin k hk) (sourceRegularThrough_mono hreg hwindow) htests
  have hmass : (∑k∈K,
      ((failedDiscretePlanarCenters epsilon A k (boundaryNet A parent R k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5))≤
      ∑k∈K,((failedPrefixCenters n A k (boundaryNet A parent R k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5) := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (hsub k hk)
  exact (mul_le_mul_of_nonneg_left hmass (prefixTopThreshold_pos n).le).trans
    (failed_prefix_centers_packing hreg parent hR K hradii hcapacity houter hL)

end
end RicciVerification.L1DiscretePlanarPacking
end

#print axioms RicciVerification.L1DiscretePlanarPacking.constant_symmetricPlanarBoxCut
#print axioms RicciVerification.L1DiscretePlanarPacking.planarAlternative_coefficients
#print axioms RicciVerification.L1DiscretePlanarPacking.PlanarApproximationAt
#print axioms RicciVerification.L1DiscretePlanarPacking.exists_uniform_finite_planar_test
#print axioms RicciVerification.L1DiscretePlanarPacking.exists_fourteenR_local_planar_test
#print axioms RicciVerification.L1DiscretePlanarPacking.planar_test_vertical_band_le
#print axioms RicciVerification.L1DiscretePlanarPacking.failedDiscretePlanarCenters
#print axioms RicciVerification.L1DiscretePlanarPacking.exists_uniform_failed_discrete_planar_packing
