module

public import RicciVerification.HeisenbergFiniteChargeApproximation
public import RicciVerification.L1SimultaneousGoodScale
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Packing ALL centers that fail the actual finite charge/model tests.

Primary Codex AI implementation. This author also assembled the preceding
phase and classification pipeline and is excluded from independent review
of these bodies. The separately credited mathematical_review finite-test,
source_inventory geometry and existing actual global-charge/packing proofs
retain their authorship. This module performs no independent-kernel replay.

For fixed B,n, a positive top-band threshold and one low-band cutoff are
chosen BEFORE any cut, center, radius or regularity horizon. Actual top-band
smallness in the largest prefix window implies EVERY smaller-window test.
The finite source cut remains GLOBAL when next crossings/run scales are
computed. A failed normalized test therefore lies in the ACTUAL finite union
of large-charge centers. Existing endpoint multiplicity and run-scale packing
then bound the total fifth-power mass across ALL eligible boundary-net centers
and dyadic levels. No good-center selection or preservation of a bad profile
is supplied as a premise.

The model-approximation packing theorem uses an explicit proved-or-to-be-proved
zero-defect classifier as its auxiliary input, instantiating the already
proved varying-cut finite-test theorem. It does not postulate that classifier
as an axiom. Its outer crossing budget and local test horizons are explicit.
The theorem can be instantiated with N=14*R0 when its SMALL local radii fit;
it never replaces the source 14*R0 regularity hypothesis by a larger horizon.
No corona decomposition, coherent nesting, intrinsic graph or NY endpoint is
asserted. All sets/nets, local L1 errors and word balls are the actual owned
objects, with empty model/center/level families included as stated.

Canonical Archimedean power growth, positive real division, finite filters,
nonnegative sums, powers and casts retain the pinned Mathlib Apache 2.0
notices and original contributors, including Mario Carneiro, Jeremy Avigad,
Johannes Hoelzl, Yury Kudryashov, Robert Y. Lewis and Yael Dillies. No copied
proof body is attributed to this module's author.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open Set
open scoped BigOperators Pointwise
namespace RicciVerification.L1FiniteTestPacking
noncomputable section
open Lattice L1Perimeter L1CountableGoodScale L1AnchoredChargeLimit
open L1MacroscopicChargeBands L1MacroscopicChargePacking
open L1SimultaneousGoodScale L1BoundaryNetMass
open HeisenbergCoordinateMeasure HeisenbergFiniteChargeApproximation
attribute [local instance] Classical.propDecidable

def prefixChargeHorizon (n : ℕ) : ℕ :=
  14*(n+5)+(n+1)*(n+1)+(n+1)

def prefixChargeBudget (B n : ℕ) : ℝ :=
  (((n+1)*B^5*(prefixChargeHorizon n)^5 : ℕ) : ℝ)

def prefixTopThreshold (n : ℕ) : ℝ :=
  prefixEta n/(8*((n+1 : ℕ) : ℝ))

theorem prefixTopThreshold_pos (n : ℕ) : 0<prefixTopThreshold n := by
  unfold prefixTopThreshold
  exact div_pos (prefixEta_pos n) (by positivity)

theorem exists_prefix_charge_cutoff (B n : ℕ) :
    ∃L : ℕ,prefixChargeBudget B n/(2 : ℝ)^L+
      4*((n+1 : ℕ) : ℝ)*prefixTopThreshold n≤prefixEta n := by
  have heta := prefixEta_pos n
  obtain ⟨L,hL⟩ := add_one_pow_unbounded_of_pos
    (2*prefixChargeBudget B n/prefixEta n) (by norm_num : (0 : ℝ)<1)
  have hL' : 2*prefixChargeBudget B n/prefixEta n<(2 : ℝ)^L := by
    simpa only [one_add_one_eq_two] using hL
  have hmul := (div_lt_iff₀ heta).mp hL'
  have hlow : prefixChargeBudget B n/(2 : ℝ)^L<prefixEta n/2 := by
    apply (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ)<2) L)).mpr
    nlinarith only [hmul]
  have hthreshold : 4*((n+1 : ℕ) : ℝ)*prefixTopThreshold n=prefixEta n/2 := by
    unfold prefixTopThreshold
    have hn : ((n+1 : ℕ) : ℝ)≠0 := by positivity
    field_simp [hn] <;> ring
  refine ⟨L,?_⟩
  rw [hthreshold]
  linarith only [hlow]

theorem prefix_coefficient_le (n H M : ℕ) (hH : H≤n+1) (hM : M≤n+1) :
    14*(H+4)+M*(n+1)+(n+1)≤prefixChargeHorizon n := by
  have hh := Nat.mul_le_mul_left 14 (show H+4≤n+5 by omega)
  have hm := Nat.mul_le_mul_right (n+1) hM
  unfold prefixChargeHorizon
  omega

/-- One actual large-window top-band test pays ALL smaller normalized tests. -/
theorem prefix_tests_of_simultaneouslyGood
    {A : Finset (Point 2)} {B N n k L : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hcapacity : prefixChargeHorizon n*2^k≤N)
    (hcutoff : prefixChargeBudget B n/(2 : ℝ)^L+
      4*((n+1 : ℕ) : ℝ)*prefixTopThreshold n≤prefixEta n)
    (hgood : simultaneouslyGood A (prefixDirections n) (prefixDirections_proj n)
      a (n+1) (n+1) L k (prefixTopThreshold n)) :
    AnchoredPrefixChargeTests n A a (2^k) := by
  intro g hg H hH M hM hMn
  have hr : 1≤(2 : ℕ)^k := Nat.one_le_two_pow
  have hC := prefix_coefficient_le n H M hH hMn
  have hN : (14*(H+4)+M*(n+1)+(n+1))*2^k≤N :=
    (Nat.mul_le_mul_right (2^k) hC).trans hcapacity
  have hbudget :
      ((n+1 : ℕ) : ℝ)*(B : ℝ)^5*
        ((14*(H+4)+M*(n+1)+(n+1) : ℕ) : ℝ)^5≤prefixChargeBudget B n := by
    have hnat := Nat.mul_le_mul_left ((n+1)*B^5) (Nat.pow_le_pow_left hC 5)
    unfold prefixChargeBudget
    exact_mod_cast hnat
  have hbound :
      anchoredWeightedCharge A g (prefixDirections_proj n g hg) a H M (2^k)/
        (((2^k : ℕ) : ℝ)^6)≤
      prefixChargeBudget B n/(2 : ℝ)^L+4*(M : ℝ)*prefixTopThreshold n := by
    apply macroscopic_charge_band_bound hM hr L
      (anchoredCharge A g (prefixDirections_proj n g hg) a H M (2^k))
      (prefixChargeBudget B n) (prefixTopThreshold n) (Nat.cast_nonneg _)
      (prefixTopThreshold_pos n).le
    · intro j _hj
      exact Nat.cast_nonneg _
    · exact (regular_anchored_charge_total hreg hr a g (prefixDirections_proj n g hg)
        (prefixDirections_word n g hg) hN (macroscopicScaleSet M (2^k))).trans
        (mul_le_mul_of_nonneg_right hbudget (by positivity))
    · intro j hj hhigh
      have hlarge : j∈dyadicHighBand (macroscopicScaleSet (n+1) (2^k)) (2^k) L :=
        dyadicHighBand_mono_window hM hr hMn L (Finset.mem_filter.mpr ⟨hj,hhigh⟩)
      have hmono :
          anchoredCharge A g (prefixDirections_proj n g hg) a H M (2^k) j≤
          anchoredCharge A g (prefixDirections_proj n g hg) a (n+1) (n+1) (2^k) j := by
        unfold anchoredCharge
        exact_mod_cast localSourceRunCharge_mono_region A g (prefixDirections_proj n g hg)
          _ _ (anchoredEndpointRegion_mono a g hH hMn (2^k)) j
      exact hmono.trans (hgood g hg j hlarge).le
  have hMreal : (M : ℝ)≤((n+1 : ℕ) : ℝ) := by exact_mod_cast hMn
  have hmult : 4*(M : ℝ)*prefixTopThreshold n≤
      4*((n+1 : ℕ) : ℝ)*prefixTopThreshold n :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMreal (by norm_num : (0 : ℝ)≤4))
      (prefixTopThreshold_pos n).le
  have hsum : prefixChargeBudget B n/(2 : ℝ)^L+
      4*(M : ℝ)*prefixTopThreshold n≤prefixEta n := by
    linarith only [hmult,hcutoff]
  exact hbound.trans hsum

def failedPrefixCenters (n : ℕ) (A : Finset (Point 2)) (k : ℕ)
    (S : Finset (Point 2)) : Finset (Point 2) :=
  S.filter (fun a => ¬AnchoredPrefixChargeTests n A a (2^k))

theorem failed_prefix_centers_subset
    {A : Finset (Point 2)} {B N n k L : ℕ}
    (hreg : SourceRegularThrough A B N) (S : Finset (Point 2))
    (hcapacity : prefixChargeHorizon n*2^k≤N)
    (hcutoff : prefixChargeBudget B n/(2 : ℝ)^L+
      4*((n+1 : ℕ) : ℝ)*prefixTopThreshold n≤prefixEta n) :
    failedPrefixCenters n A k S⊆
      familyBadCenters A (prefixDirections n) (prefixDirections_proj n)
        (n+1) (n+1) L (prefixTopThreshold n) k S := by
  intro a ha
  obtain ⟨haS,hfail⟩ := Finset.mem_filter.mp ha
  by_contra hnot
  exact hfail (prefix_tests_of_simultaneouslyGood hreg a hcapacity hcutoff
    (outside_familyBadCenters_good A (prefixDirections n) (prefixDirections_proj n)
      (n+1) (n+1) L (prefixTopThreshold n) k S a haS hnot))

/-- Every failed test center and every eligible dyadic level is counted. -/
theorem failed_prefix_centers_packing
    {A : Finset (Point 2)} {B N n L R rho : ℕ}
    (hreg : SourceRegularThrough A B N) (parent : Point 2) (hR : 1≤R)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (hcapacity : prefixChargeHorizon n*rho≤N)
    (houter : R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N)
    (hcutoff : prefixChargeBudget B n/(2 : ℝ)^L+
      4*((n+1 : ℕ) : ℝ)*prefixTopThreshold n≤prefixEta n) :
    prefixTopThreshold n*(∑k∈K,
      ((failedPrefixCenters n A k (boundaryNet A parent R k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5))≤
      ((prefixDirections n).card : ℝ)*
        regularBadMassBudget B (n+1) (n+1) (n+1) L R rho := by
  have hmass : (∑k∈K,
      ((failedPrefixCenters n A k (boundaryNet A parent R k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5))≤
      familyBadNetMass A (prefixDirections n) (prefixDirections_proj n)
        parent (n+1) (n+1) L R (prefixTopThreshold n) K := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card
      (failed_prefix_centers_subset hreg (boundaryNet A parent R k)
        ((Nat.mul_le_mul_left (prefixChargeHorizon n) (hradii k hk)).trans hcapacity) hcutoff)
  exact (mul_le_mul_of_nonneg_left hmass (prefixTopThreshold_pos n).le).trans
    (actual_regular_family_bad_mass hreg (prefixDirections_proj n) (prefixDirections_word n)
      (by omega) parent hR K hradii (by simpa only [Nat.add_assoc] using houter)
      (prefixTopThreshold_pos n).le)

def failedModelCenters (models : Set (Set (CoordinateSpace 2)))
    (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (k : ℕ)
    (S : Finset (Point 2)) : Finset (Point 2) :=
  S.filter (fun a => ¬∃E : Set (CoordinateSpace 2),E∈models ∧
    localCutError H ((2^k : ℕ) : ℝ) (a⁻¹ • A) E<epsilon)

/-- Conditional only on the explicit zero-defect classifier, the finite-test
selection and ALL failed-region packing are derived together. -/
theorem exists_uniform_failed_model_packing
    (models : Set (Set (CoordinateSpace 2)))
    (hclass : ClassifiesZeroBoxDefects models)
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (K : Finset ℕ),SourceRegularThrough A B N → 1≤R →
      (∀k∈K,n+1≤2^k) → (∀k∈K,2^k≤rho) →
      prefixChargeHorizon n*rho≤N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N →
      prefixTopThreshold n*(∑k∈K,
        ((failedModelCenters models H epsilon A k (boundaryNet A parent R k)).card : ℝ)*
          (((2^k : ℕ) : ℝ)^5))≤
        ((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) L R rho := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_recentered_model_test
    models hclass B H epsilon hepsilon
  obtain ⟨L,hL⟩ := exists_prefix_charge_cutoff B n
  refine ⟨n,L,?_⟩
  intro A N parent R rho K hreg hR hmin hradii hcapacity houter
  have hsub (k : ℕ) (hk : k∈K) :
      failedModelCenters models H epsilon A k (boundaryNet A parent R k)⊆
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
      ((failedModelCenters models H epsilon A k (boundaryNet A parent R k)).card : ℝ)*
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
end RicciVerification.L1FiniteTestPacking
end

#print axioms RicciVerification.L1FiniteTestPacking.prefixChargeHorizon
#print axioms RicciVerification.L1FiniteTestPacking.prefixChargeBudget
#print axioms RicciVerification.L1FiniteTestPacking.prefixTopThreshold
#print axioms RicciVerification.L1FiniteTestPacking.prefixTopThreshold_pos
#print axioms RicciVerification.L1FiniteTestPacking.exists_prefix_charge_cutoff
#print axioms RicciVerification.L1FiniteTestPacking.prefix_coefficient_le
#print axioms RicciVerification.L1FiniteTestPacking.prefix_tests_of_simultaneouslyGood
#print axioms RicciVerification.L1FiniteTestPacking.failedPrefixCenters
#print axioms RicciVerification.L1FiniteTestPacking.failed_prefix_centers_subset
#print axioms RicciVerification.L1FiniteTestPacking.failed_prefix_centers_packing
#print axioms RicciVerification.L1FiniteTestPacking.failedModelCenters
#print axioms RicciVerification.L1FiniteTestPacking.exists_uniform_failed_model_packing
