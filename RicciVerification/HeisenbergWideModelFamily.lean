module

public import RicciVerification.HeisenbergWideDiscretePlanarApproximation
public import RicciVerification.L1CrossingPlaneWitness
public import RicciVerification.L1NestedInnerCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Concrete wide affine models and packing of their actual failed centers.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf and excluded from independent body review. Prior contributions include
the actual wide-window approximation, crossing-plane witness, characteristic
covariance, LEFT regularity translation, phase and classification suppliers,
inner-cell construction and separately recorded reviews/research. The initial
draft is source-only; any later authorized focused check of THIS changed leaf
with cached imports is separately receipted. No ancestor rebuild, full-closure
audit or Comparator result is asserted.

An AffineModel records the ACTUAL source symmetricAffineValue coefficients
with ADDITIVE constant d. modelAt H epsilon A a r chooses an actual strict
wide approximant when one exists, and otherwise the explicit zero model.
Good is the literal finite disagreement bound of that chosen model and is
proved equivalent to the accepted wide-approximation existence predicate.
No desired geometric model property is assumed or built into the choice.

At an actual inside crossing, H>=2, r>=1, r<=N and B^6*epsilon<1 derive
functional nonconstancy, unit normalization and the SAME uniform inner-cube
witness radius, independently of any lag, ratio cap or tolerance. Only the
geometric containment of ball(r+1) is used; the original regularity horizon
is still r<=N. No gamma nonzero or tilted-model assertion is made.

For every finite collection of eligible levels, failed actual wide models
are included in the existing failed SAME-r prefix tests. The original
finite-direction budget, source capacity and outer-region guards are retained.
The 16^j innerNet specialization is the literal injective reindexing k=4*j
of the already constructed boundary hierarchy. It introduces neither new
nets nor rescaled tests, and covers empty level sets and level zero under
the displayed eligibility guards. This is not a corona or NY endpoint.

The source approximation/classification and endpoint packing retain the
separate mathematical_review, lean_reuse_review and Primary implementation
and proof-fix provenance of their imported modules. Canonical finite-set
filter/cardinality, image/sum reindexing, choice, and ordered-field APIs retain
their pinned Lean/Mathlib Apache 2.0 notices and original contributors.
No canonical implementation is copied or modified; no new global instance,
custom axiom or raw-point metric/measure instance is introduced.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Set
open scoped Pointwise symmDiff BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.HeisenbergWideModelFamily
noncomputable section
open RicciVerification.Lattice L1Perimeter L1OrientedPlaneStability
open HeisenbergCoordinateMeasure L1CharacteristicCenterCovariance
open L1CrossingPlaneWitness HeisenbergWideDiscretePlanarApproximation
open L1NestedBoundaryNets L1NestedInnerCells L1BoundaryNetMass
open L1FiniteTestPacking L1CountableGoodScale
open L1MacroscopicChargePacking HeisenbergFiniteChargeApproximation
attribute [local instance] Classical.propDecidable

structure AffineModel where
  alpha : Fin 2 → ℝ
  beta : Fin 2 → ℝ
  gamma : ℝ
  d : ℝ

def zeroModel : AffineModel := ⟨0,0,0,0⟩

def modelCut (m : AffineModel) (a : Point 2) (R : ℕ) : Finset (Point 2) :=
  symmetricPlanarBoxCut m.alpha m.beta m.gamma m.d a R

def modelRegion (H : ℕ) (a : Point 2) (r : ℕ) : Finset (Point 2) :=
  a • integerBox 2 (H*r)

def modelError (H : ℕ) (A : Finset (Point 2)) (a : Point 2) (r : ℕ)
    (m : AffineModel) : ℝ :=
  (((A∆modelCut m a (H*r))∩modelRegion H a r).card : ℝ)

def WideApprox (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (a : Point 2) (r : ℕ) : Prop :=
  ∃m : AffineModel,modelError H A a r m < epsilon*(r : ℝ)^6

theorem wideApprox_iff_widePlanarApproximationAt
    (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    WideApprox H epsilon A a r ↔ WidePlanarApproximationAt H epsilon A a r := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m.alpha,m.beta,m.gamma,m.d,hm⟩
  · rintro ⟨alpha,beta,gamma,d,hm⟩
    exact ⟨⟨alpha,beta,gamma,d⟩,hm⟩

/-- An actual approximant is chosen only when existence has already been proved. -/
def modelAt (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (a : Point 2)
    (r : ℕ) : AffineModel :=
  if h : WideApprox H epsilon A a r then Classical.choose h else zeroModel

def Good (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (a : Point 2)
    (r : ℕ) : Prop :=
  modelError H A a r (modelAt H epsilon A a r) < epsilon*(r : ℝ)^6

theorem modelAt_error_of_wideApprox {H : ℕ} {epsilon : ℝ}
    {A : Finset (Point 2)} {a : Point 2} {r : ℕ}
    (h : WideApprox H epsilon A a r) :
    modelError H A a r (modelAt H epsilon A a r) < epsilon*(r : ℝ)^6 := by
  unfold modelAt
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem good_iff_wideApprox (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (a : Point 2) (r : ℕ) :
    Good H epsilon A a r ↔ WideApprox H epsilon A a r := by
  constructor
  · intro h
    exact ⟨modelAt H epsilon A a r,h⟩
  · exact modelAt_error_of_wideApprox

theorem good_iff_widePlanarApproximationAt
    (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    Good H epsilon A a r ↔ WidePlanarApproximationAt H epsilon A a r :=
  (good_iff_wideApprox H epsilon A a r).trans
    (wideApprox_iff_widePlanarApproximationAt H epsilon A a r)

theorem modelAt_error {H : ℕ} {epsilon : ℝ} {A : Finset (Point 2)}
    {a : Point 2} {r : ℕ} (h : Good H epsilon A a r) :
    (((A∆modelCut (modelAt H epsilon A a r) a (H*r))∩
      modelRegion H a r).card : ℝ) < epsilon*(r : ℝ)^6 := h

theorem modelError_eq_affineDisagreement (H : ℕ) (A : Finset (Point 2))
    (a : Point 2) (r : ℕ) (m : AffineModel) :
    modelError H A a r m =
      ((affineDisagreement A (modelRegion H a r) m.alpha m.beta m.gamma m.d).card : ℝ) := by
  unfold modelError modelCut modelRegion
  rw [affineDisagreement_eq_box_symmDiff]

def modelPlane (m : AffineModel) (a : Point 2) (s : ℝ) : PlaneParam :=
  recenteredPlane m.alpha m.beta m.gamma m.d (pointEquiv 2 (realify a)) s

/-- The extra one is geometric only, not a change of the regularity horizon. -/
theorem leftWordBall_subset_modelRegion {H r : ℕ} (hH : 2 ≤ H) (hr : 1 ≤ r)
    (a : Point 2) :
    leftWordBall a (r+1) ⊆ modelRegion H a r := by
  have hrad : r+1 ≤ H*r := by
    have hmul := Nat.mul_le_mul_right r hH
    omega
  intro x hx
  have hbox := (source_integer_box_geometry a (by omega : 1 ≤ r+1)).1 hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hbox
  exact Finset.mem_smul_finset.mpr ⟨y,integerBox_monotone hrad hy,rfl⟩

theorem modelAt_error_small {H B r : ℕ} {epsilon : ℝ}
    {A : Finset (Point 2)} {a : Point 2}
    (hr : 1 ≤ r) (hepsilon : (B : ℝ)^6*epsilon < 1)
    (hgood : Good H epsilon A a r) :
    B^6*(affineDisagreement A (modelRegion H a r)
      (modelAt H epsilon A a r).alpha (modelAt H epsilon A a r).beta
      (modelAt H epsilon A a r).gamma (modelAt H epsilon A a r).d).card < r^6 := by
  have he := hgood
  change modelError H A a r (modelAt H epsilon A a r) <
    epsilon*(r : ℝ)^6 at he
  rw [modelError_eq_affineDisagreement] at he
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have hsmall : (B : ℝ)^6*
      ((affineDisagreement A (modelRegion H a r)
        (modelAt H epsilon A a r).alpha (modelAt H epsilon A a r).beta
        (modelAt H epsilon A a r).gamma (modelAt H epsilon A a r).d).card : ℝ) <
        (r : ℝ)^6 := by
    calc
      _ ≤ (B : ℝ)^6*(epsilon*(r : ℝ)^6) :=
        mul_le_mul_of_nonneg_left he.le (by positivity)
      _ = ((B : ℝ)^6*epsilon)*(r : ℝ)^6 := by ring
      _ < 1*(r : ℝ)^6 := mul_lt_mul_of_pos_right hepsilon (pow_pos hrpos 6)
      _ = _ := one_mul _
  exact_mod_cast hsmall

/-- Nonconstancy and a fixed inner witness are consequences of the actual crossing. -/
theorem modelAt_crossing_witness {A : Finset (Point 2)} {B N H r : ℕ}
    {epsilon : ℝ} (hreg : SourceRegularThrough A B N)
    (a : Point 2) (step : Letter 2) (ha : a∈A) (hout : a*step.value∉A)
    (hH : 2 ≤ H) (hr : 1 ≤ r) (hrN : r ≤ N)
    (hepsilon : (B : ℝ)^6*epsilon < 1) (hgood : Good H epsilon A a r) :
    coefficientFunctional (modelAt H epsilon A a r).alpha
      (modelAt H epsilon A a r).beta (modelAt H epsilon A a r).gamma ≠ 0 ∧
      ‖(modelPlane (modelAt H epsilon A a r) a (r : ℝ)).1‖=1 ∧
      ∃x∈euclideanCube sourcePlaneWitnessRadius,
        ⟪(modelPlane (modelAt H epsilon A a r) a (r : ℝ)).1,x⟫_ℝ =
          (modelPlane (modelAt H epsilon A a r) a (r : ℝ)).2 := by
  exact crossing_recenteredPlane_cube_witness hreg a step ha hout hr hrN
    (modelAt H epsilon A a r).alpha (modelAt H epsilon A a r).beta
    (modelAt H epsilon A a r).gamma (modelAt H epsilon A a r).d
    (leftWordBall_subset_modelRegion hH hr a) (modelAt_error_small hr hepsilon hgood)

theorem innerNet_modelAt_crossing_witness
    {A : Finset (Point 2)} {B N H R j : ℕ} {epsilon : ℝ}
    (hreg : SourceRegularThrough A B N) (parent a : Point 2)
    (ha : a∈innerNet (actualBoundaryStarts A parent R) j)
    (hH : 2 ≤ H) (hrN : innerRadius j ≤ N)
    (hepsilon : (B : ℝ)^6*epsilon < 1)
    (hgood : Good H epsilon A a (innerRadius j)) :
    coefficientFunctional (modelAt H epsilon A a (innerRadius j)).alpha
      (modelAt H epsilon A a (innerRadius j)).beta
      (modelAt H epsilon A a (innerRadius j)).gamma ≠ 0 ∧
      ‖(modelPlane (modelAt H epsilon A a (innerRadius j)) a (innerRadius j : ℝ)).1‖=1 ∧
      ∃x∈euclideanCube sourcePlaneWitnessRadius,
        ⟪(modelPlane (modelAt H epsilon A a (innerRadius j)) a
          (innerRadius j : ℝ)).1,x⟫_ℝ =
          (modelPlane (modelAt H epsilon A a (innerRadius j)) a (innerRadius j : ℝ)).2 := by
  obtain ⟨haA,_haBall,step,hout⟩ :=
    (mem_actualBoundaryStarts_iff A parent a R).mp
      (innerNet_subset (actualBoundaryStarts A parent R) j ha)
  exact modelAt_crossing_witness hreg a step haA hout hH
    (innerRadius_pos j) hrN hepsilon hgood

def failedWideCenters (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (r : ℕ) (S : Finset (Point 2)) : Finset (Point 2) :=
  S.filter (fun a => ¬WideApprox H epsilon A a r)

theorem failedWideCenters_eq_filter_not_good (H : ℕ) (epsilon : ℝ)
    (A : Finset (Point 2)) (r : ℕ) (S : Finset (Point 2)) :
    failedWideCenters H epsilon A r S =
      S.filter (fun a => ¬Good H epsilon A a r) := by
  ext a
  simp only [failedWideCenters,Finset.mem_filter,good_iff_wideApprox]

/-- The actual chosen model is good at every center passing the SAME-r tests. -/
theorem exists_uniform_finite_good_model_test
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1 ≤ r → SourceRegularThrough A B ((n+1)*r) →
        AnchoredPrefixChargeTests n A a r → Good H epsilon A a r := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_wide_planar_test B H epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a r hr hreg htests
  exact (good_iff_widePlanarApproximationAt H epsilon A a r).mpr
    (hn A a r hr hreg htests)

/-- All failed WIDE models on the actual boundary hierarchy, with the
original capacity, outer region and minimum-radius guards unchanged. -/
theorem exists_boundaryLevel_failed_wide_packing
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (K : Finset ℕ),SourceRegularThrough A B N → 1 ≤ R →
      (∀k∈K,n+1 ≤ 2^k) → (∀k∈K,2^k ≤ rho) →
      prefixChargeHorizon n*rho ≤ N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1) ≤ N →
      prefixTopThreshold n*
        (∑k∈K,((failedWideCenters H epsilon A (2^k)
          (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5)) ≤
        ((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) L R rho := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_good_model_test B H epsilon hepsilon
  obtain ⟨L,hL⟩ := exists_prefix_charge_cutoff B n
  refine ⟨n,L,?_⟩
  intro A N parent R rho K hreg hR hmin hradii hcapacity houter
  have hsub (k : ℕ) (hk : k∈K) :
      failedWideCenters H epsilon A (2^k) (boundaryLevel A parent R k) ⊆
        failedPrefixCenters n A k (boundaryLevel A parent R k) := by
    intro a ha
    obtain ⟨haLevel,hfail⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haLevel,?_⟩
    intro htests
    apply hfail
    have hnC : n+1 ≤ prefixChargeHorizon n := by
      unfold prefixChargeHorizon
      omega
    have hwindow : (n+1)*2^k ≤ N :=
      (Nat.mul_le_mul_right (2^k) hnC).trans
        ((Nat.mul_le_mul_left (prefixChargeHorizon n) (hradii k hk)).trans hcapacity)
    exact (good_iff_wideApprox H epsilon A a (2^k)).mp
      (hn A a (2^k) (hmin k hk) (sourceRegularThrough_mono hreg hwindow) htests)
  have hmass :
      (∑k∈K,((failedWideCenters H epsilon A (2^k)
        (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5)) ≤
        ∑k∈K,((failedPrefixCenters n A k
          (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5) := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (hsub k hk)
  exact (mul_le_mul_of_nonneg_left hmass (prefixTopThreshold_pos n).le).trans
    (boundaryLevel_failed_prefix_packing hreg parent hR K hradii hcapacity houter hL)

theorem innerNet_eq_boundaryLevel (A : Finset (Point 2)) (parent : Point 2)
    (R j : ℕ) :
    innerNet (actualBoundaryStarts A parent R) j = boundaryLevel A parent R (4*j) := rfl

/-- Literal every-fourth-level specialization; no independent centers or tests. -/
theorem exists_innerNet_failed_wide_packing
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (J : Finset ℕ),SourceRegularThrough A B N → 1 ≤ R →
      (∀j∈J,n+1 ≤ innerRadius j) → (∀j∈J,innerRadius j ≤ rho) →
      prefixChargeHorizon n*rho ≤ N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1) ≤ N →
      prefixTopThreshold n*
        (∑j∈J,((failedWideCenters H epsilon A (innerRadius j)
          (innerNet (actualBoundaryStarts A parent R) j)).card : ℝ)*
            ((innerRadius j : ℝ)^5)) ≤
        ((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) L R rho := by
  obtain ⟨n,L,hn⟩ := exists_boundaryLevel_failed_wide_packing B H epsilon hepsilon
  refine ⟨n,L,?_⟩
  intro A N parent R rho J hreg hR hmin hradii hcapacity houter
  let K := J.image (fun j : ℕ => 4*j)
  have hmin' : ∀k∈K,n+1 ≤ 2^k := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    simpa only [←innerRadius_eq_dyadic] using hmin j hj
  have hradii' : ∀k∈K,2^k ≤ rho := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    simpa only [←innerRadius_eq_dyadic] using hradii j hj
  have hp := hn A N parent R rho K hreg hR hmin' hradii' hcapacity houter
  have hs :
      (∑k∈K,((failedWideCenters H epsilon A (2^k)
        (boundaryLevel A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5)) =
      ∑j∈J,((failedWideCenters H epsilon A (innerRadius j)
        (innerNet (actualBoundaryStarts A parent R) j)).card : ℝ)*
          ((innerRadius j : ℝ)^5) := by
    dsimp only [K]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _hj
      rw [←innerRadius_eq_dyadic]
      rfl
    · intro j _hj l _hl he
      change 4*j=4*l at he
      omega
  rw [hs] at hp
  exact hp

end
end RicciVerification.HeisenbergWideModelFamily
end

#print axioms RicciVerification.HeisenbergWideModelFamily.AffineModel
#print axioms RicciVerification.HeisenbergWideModelFamily.zeroModel
#print axioms RicciVerification.HeisenbergWideModelFamily.modelCut
#print axioms RicciVerification.HeisenbergWideModelFamily.modelRegion
#print axioms RicciVerification.HeisenbergWideModelFamily.modelError
#print axioms RicciVerification.HeisenbergWideModelFamily.WideApprox
#print axioms RicciVerification.HeisenbergWideModelFamily.wideApprox_iff_widePlanarApproximationAt
#print axioms RicciVerification.HeisenbergWideModelFamily.modelAt
#print axioms RicciVerification.HeisenbergWideModelFamily.Good
#print axioms RicciVerification.HeisenbergWideModelFamily.modelAt_error_of_wideApprox
#print axioms RicciVerification.HeisenbergWideModelFamily.good_iff_wideApprox
#print axioms RicciVerification.HeisenbergWideModelFamily.good_iff_widePlanarApproximationAt
#print axioms RicciVerification.HeisenbergWideModelFamily.modelAt_error
#print axioms RicciVerification.HeisenbergWideModelFamily.modelError_eq_affineDisagreement
#print axioms RicciVerification.HeisenbergWideModelFamily.modelPlane
#print axioms RicciVerification.HeisenbergWideModelFamily.leftWordBall_subset_modelRegion
#print axioms RicciVerification.HeisenbergWideModelFamily.modelAt_error_small
#print axioms RicciVerification.HeisenbergWideModelFamily.modelAt_crossing_witness
#print axioms RicciVerification.HeisenbergWideModelFamily.innerNet_modelAt_crossing_witness
#print axioms RicciVerification.HeisenbergWideModelFamily.failedWideCenters
#print axioms RicciVerification.HeisenbergWideModelFamily.failedWideCenters_eq_filter_not_good
#print axioms RicciVerification.HeisenbergWideModelFamily.exists_uniform_finite_good_model_test
#print axioms RicciVerification.HeisenbergWideModelFamily.exists_boundaryLevel_failed_wide_packing
#print axioms RicciVerification.HeisenbergWideModelFamily.innerNet_eq_boundaryLevel
#print axioms RicciVerification.HeisenbergWideModelFamily.exists_innerNet_failed_wide_packing
