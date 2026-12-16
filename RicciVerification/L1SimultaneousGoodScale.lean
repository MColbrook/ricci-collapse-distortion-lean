module

public import RicciVerification.L1BoundaryNetMass
public import RicciVerification.L1MacroscopicChargePacking
public import Mathlib.Data.Finset.Attach
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! One actual boundary center/scale good for a finite family of directions.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author
authored the upstream macroscopic packing and boundary-net mass drafts
and participated in the run-charge/NY planning. The author is excluded
from independent complete-body reviews of this implementation. No Lean,
SSH, native checks, native logs or Comparator were run by this author.

A single GLOBAL finite cut A, parent crossing, actual original boundary
net and finite set of dyadic levels are used for EVERY g in the finite
family G. Each g retains its nonzero horizontal-projection proof and
actual word membership in ONE common word ball of radius d. No orbit
representatives, parity restrictions or truncated-cut run scales occur.

The bad set is the ACTUAL finite union of the already defined actual
badMacroscopicCenters sets. Cardinality subadditivity, nonnegative
dyadic weights and finite sum interchange prove that its weighted
mass is at most the sum of the individual weighted masses. The paid
actual regular packing therefore gives the explicit common-cost
budget card(G)*regularBadMassBudget B d H M L R rho.

The genuine lower net mass from L1BoundaryNetMass is then compared with
this derived union budget. When card(K) exceeds
7776*B^10*card(G)*regularBadMassBudget/(eta*R^5),
a center/level outside ALL actual bad sets is CONSTRUCTED. Its every
individual actual top-band charge is small for EVERY g in G. Neither
abundance nor simultaneous smallness is a premise. B>=1 is not added:
the imported actual parent-crossing mass proof derives it from scale
one. All R, local-radius and outer-energy horizon conditions remain
explicit. No useful level-count inequality is asserted automatically.

The empty family is allowed. The main numerical threshold then reduces
to nonemptiness of the level set. A separate empty-family supplier
needs only an actual parent crossing and a nonempty level set, with no
regularity or packing assumptions. An empty level set cannot provide a
chosen level, even when the direction family is empty.

This is finite-direction selection only. It does not construct a
countable-prefix or vanishing-charge subsequence, preserve any bad
vertical profile under localization, produce a corona or nested family,
prove phase coverage/classification, or establish the NY endpoint.
The owned actual regularity, net, boundary mass and packing suppliers
retain their separate draft/primary credits. Canonical finite unions,
attach subtypes, cardinal subadditivity, ordered finite sums, powers,
casts, division and ring arithmetic retain the pinned Lean/Mathlib
original Apache2 author attribution, including Mario Carneiro, Jeremy
Avigad, Johannes Hoelzl, Floris van Doorn, Yury Kudryashov, Robert Y.
Lewis and Yael Dillies. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open scoped BigOperators
namespace RicciVerification.L1SimultaneousGoodScale
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargePacking
open RicciVerification.L1MacroscopicChargeBands
open RicciVerification.L1BoundaryNetMass
attribute [local instance] Classical.propDecidable

/-- An actual finite union, indexed by the actual signed lattice directions. -/
def familyBadCenters (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2)) :
    Finset (Point 2) :=
  G.attach.biUnion (fun g => badMacroscopicCenters A g.1 (hproj g.1 g.2)
    H M L eta k S)

theorem mem_familyBadCenters (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2)) (a : Point 2) :
    a∈familyBadCenters A G hproj H M L eta k S ↔
      ∃(g : Point 2) (hg : g∈G),
        a∈badMacroscopicCenters A g (hproj g hg) H M L eta k S := by
  constructor
  · intro ha
    obtain ⟨g,_hgAttach,hga⟩ := Finset.mem_biUnion.mp ha
    exact ⟨g.1,g.2,hga⟩
  · rintro ⟨g,hg,hga⟩
    exact Finset.mem_biUnion.mpr
      ⟨⟨g,hg⟩,Finset.mem_attach G ⟨g,hg⟩,hga⟩

theorem familyBadCenters_subset (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2)) :
    familyBadCenters A G hproj H M L eta k S⊆S := by
  intro a ha
  obtain ⟨g,hg,hbad⟩ := (mem_familyBadCenters A G hproj H M L eta k S a).mp ha
  exact (Finset.mem_filter.mp hbad).1

theorem familyBadCenters_empty (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0) (hG : G=∅)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2)) :
    familyBadCenters A G hproj H M L eta k S=∅ := by
  subst G
  simp [familyBadCenters]

def familyBadNetMass (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (parent : Point 2) (H M L R : ℕ) (eta : ℝ) (K : Finset ℕ) : ℝ :=
  ∑k∈K,((familyBadCenters A G hproj H M L eta k
    (boundaryNet A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5)

/-- Actual union counting pays all directions without a disjointness assumption. -/
theorem familyBadNetMass_le_sum (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (parent : Point 2) (H M L R : ℕ) (eta : ℝ) (K : Finset ℕ) :
    familyBadNetMass A G hproj parent H M L R eta K≤
      ∑g∈G.attach,badBoundaryNetMass A g.1 (hproj g.1 g.2)
        parent H M L R eta K := by
  have hcard (k : ℕ) :
      ((familyBadCenters A G hproj H M L eta k
        (boundaryNet A parent R k)).card : ℝ)≤
      ∑g∈G.attach,((badMacroscopicCenters A g.1 (hproj g.1 g.2)
        H M L eta k (boundaryNet A parent R k)).card : ℝ) := by
    have hn :
        (familyBadCenters A G hproj H M L eta k (boundaryNet A parent R k)).card≤
        ∑g∈G.attach,(badMacroscopicCenters A g.1 (hproj g.1 g.2)
          H M L eta k (boundaryNet A parent R k)).card :=
      Finset.card_biUnion_le
    exact_mod_cast hn
  calc
    _≤∑k∈K,(∑g∈G.attach,((badMacroscopicCenters A g.1 (hproj g.1 g.2)
      H M L eta k (boundaryNet A parent R k)).card : ℝ))*(((2^k : ℕ) : ℝ)^5) := by
        unfold familyBadNetMass
        exact Finset.sum_le_sum (fun k _hk =>
          mul_le_mul_of_nonneg_right (hcard k) (by positivity))
    _=∑k∈K,∑g∈G.attach,((badMacroscopicCenters A g.1 (hproj g.1 g.2)
      H M L eta k (boundaryNet A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5) := by
        apply Finset.sum_congr rfl
        intro k _hk
        rw [Finset.sum_mul]
    _=∑g∈G.attach,∑k∈K,((badMacroscopicCenters A g.1 (hproj g.1 g.2)
      H M L eta k (boundaryNet A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5) :=
        Finset.sum_comm
    _=_ := rfl

/-- One common word-cost bound yields the exact card(G) budget. -/
theorem actual_regular_family_bad_mass
    {A G : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N)
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (hword : ∀g∈G,g∈wordBall 2 d)
    (hM : 1≤M) (parent : Point 2) (hR : 1≤R)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (houterN : R+(14*(H+4)+M*d)*rho+d≤N)
    {eta : ℝ} (heta : 0≤eta) :
    eta*familyBadNetMass A G hproj parent H M L R eta K≤
      (G.card : ℝ)*regularBadMassBudget B d H M L R rho := by
  calc
    _≤eta*(∑g∈G.attach,badBoundaryNetMass A g.1 (hproj g.1 g.2)
      parent H M L R eta K) :=
        mul_le_mul_of_nonneg_left
          (familyBadNetMass_le_sum A G hproj parent H M L R eta K) heta
    _=∑g∈G.attach,eta*badBoundaryNetMass A g.1 (hproj g.1 g.2)
      parent H M L R eta K := Finset.mul_sum _ _ _
    _≤∑_g∈G.attach,regularBadMassBudget B d H M L R rho := by
      apply Finset.sum_le_sum
      intro g _hgAttach
      exact actual_regular_bad_net_mass
        (H:=H) (M:=M) (L:=L) (R:=R) (rho:=rho)
        hreg hM g.1 (hproj g.1 g.2) (hword g.1 g.2)
        parent hR K hradii houterN eta
    _=_ := by simp

/-- All actual individual top-band charges are small for each direction in G. -/
def simultaneouslyGood (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (a : Point 2) (H M L k : ℕ) (eta : ℝ) : Prop :=
  ∀(g : Point 2) (hg : g∈G),
    ∀j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L,
      (localSourceRunCharge A g (hproj g hg)
        (anchoredEndpointRegion a H M (2^k) g) j : ℝ)<
          eta*(((2^k : ℕ) : ℝ)^5)

theorem outside_familyBadCenters_good (A G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2))
    (a : Point 2) (ha : a∈S)
    (hgood : a∉familyBadCenters A G hproj H M L eta k S) :
    simultaneouslyGood A G hproj a H M L k eta := by
  intro g hg j hj
  have hnot : a∉badMacroscopicCenters A g (hproj g hg) H M L eta k S := by
    intro hbad
    exact hgood ((mem_familyBadCenters A G hproj H M L eta k S a).mpr
      ⟨g,hg,hbad⟩)
  exact not_bad_center_top_charge_lt A g (hproj g hg) H M L eta k S a ha hnot j hj

/-- No regularity/packing is needed for an empty direction family, but an
actual chosen level still requires the finite level set to be nonempty. -/
theorem exists_empty_family_good_scale
    (A G : Finset (Point 2)) (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0) (hG : G=∅)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (R H M L : ℕ) (eta : ℝ)
    (K : Finset ℕ) (hK : K.Nonempty) :
    ∃k∈K,∃a∈boundaryNet A parent R k,
      a∈A ∧ a∈leftWordBall parent R ∧ (∃t : Letter 2,a*t.value∉A) ∧
        simultaneouslyGood A G hproj a H M L k eta := by
  obtain ⟨k,hk⟩ := hK
  obtain ⟨a,haNet⟩ := boundaryNet_nonempty_of_crossing A parent s ha has R k
  have hdata := (boundaryNet_spec A parent R k).1 a haNet
  refine ⟨k,hk,a,haNet,hdata.1,hdata.2.1,hdata.2.2,?_⟩
  intro g hg
  have hgEmpty : g∈(∅ : Finset (Point 2)) := by simpa only [hG] using hg
  exact False.elim (Finset.notMem_empty g hgEmpty)

/-- The constructed center avoids the actual union of all direction-bad sets. -/
theorem exists_not_bad_family_center
    {A G : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N)
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (hword : ∀g∈G,g∈wordBall 2 d)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (hcoverN : 3*rho≤N) (hM : 1≤M)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (houterN : R+(14*(H+4)+M*d)*rho+d≤N)
    {eta : ℝ} (heta : 0<eta)
    (hlevels :
      (7776*(B : ℝ)^10*((G.card : ℝ)*regularBadMassBudget B d H M L R rho))/
        (eta*(R : ℝ)^5)<(K.card : ℝ)) :
    ∃k∈K,∃a∈boundaryNet A parent R k,
      a∉familyBadCenters A G hproj H M L eta k (boundaryNet A parent R k) := by
  by_contra hnone
  have heq (k : ℕ) (hk : k∈K) :
      familyBadCenters A G hproj H M L eta k (boundaryNet A parent R k)=
        boundaryNet A parent R k := by
    apply Finset.ext
    intro a
    constructor
    · intro hbad
      exact familyBadCenters_subset A G hproj H M L eta k (boundaryNet A parent R k) hbad
    · intro haNet
      by_contra hnot
      exact hnone ⟨k,hk,a,haNet,hnot⟩
  have hmassEq : familyBadNetMass A G hproj parent H M L R eta K=
      boundaryNetMass A parent R K := by
    unfold familyBadNetMass boundaryNetMass
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq k hk]
  have hlower := boundaryNet_multiscale_mass hreg parent s ha has hR hRN K
    (fun k hk => (Nat.mul_le_mul_left 3 (hradii k hk)).trans hcoverN)
  have hupper := actual_regular_family_bad_mass
    (H:=H) (M:=M) (L:=L) (R:=R) (rho:=rho)
    hreg hproj hword hM parent hR K hradii houterN heta.le
  rw [hmassEq] at hupper
  have hRpos : (0 : ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hsize :
      7776*(B : ℝ)^10*((G.card : ℝ)*regularBadMassBudget B d H M L R rho)<
        (K.card : ℝ)*(eta*(R : ℝ)^5) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ)<eta*(R : ℝ)^5)).mp hlevels
  have hcombined : (K.card : ℝ)*(eta*(R : ℝ)^5)≤
      7776*(B : ℝ)^10*((G.card : ℝ)*regularBadMassBudget B d H M L R rho) := by
    calc
      _=eta*((K.card : ℝ)*(R : ℝ)^5) := by ring
      _≤eta*(7776*(B : ℝ)^10*boundaryNetMass A parent R K) :=
        mul_le_mul_of_nonneg_left hlower heta.le
      _=(7776*(B : ℝ)^10)*(eta*boundaryNetMass A parent R K) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hupper (by positivity)
  exact (not_lt_of_ge hcombined) hsize

/-- Actual simultaneous finite-direction good-center selection. No
separate abundance, union-packing or simultaneous-smallness premise remains. -/
theorem exists_simultaneous_good_scale
    {A G : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N)
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (hword : ∀g∈G,g∈wordBall 2 d)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (hcoverN : 3*rho≤N) (hM : 1≤M)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (houterN : R+(14*(H+4)+M*d)*rho+d≤N)
    {eta : ℝ} (heta : 0<eta)
    (hlevels :
      (7776*(B : ℝ)^10*((G.card : ℝ)*regularBadMassBudget B d H M L R rho))/
        (eta*(R : ℝ)^5)<(K.card : ℝ)) :
    ∃k∈K,∃a∈boundaryNet A parent R k,
      a∈A ∧ a∈leftWordBall parent R ∧ (∃t : Letter 2,a*t.value∉A) ∧
        simultaneouslyGood A G hproj a H M L k eta := by
  obtain ⟨k,hk,a,haNet,hgood⟩ := exists_not_bad_family_center
    hreg hproj hword parent s ha has hR hRN hcoverN hM K hradii houterN heta hlevels
  have hdata := (boundaryNet_spec A parent R k).1 a haNet
  refine ⟨k,hk,a,haNet,hdata.1,hdata.2.1,hdata.2.2,?_⟩
  exact outside_familyBadCenters_good A G hproj H M L eta k
    (boundaryNet A parent R k) a haNet hgood

end
end RicciVerification.L1SimultaneousGoodScale

#print axioms RicciVerification.L1SimultaneousGoodScale.familyBadCenters
#print axioms RicciVerification.L1SimultaneousGoodScale.mem_familyBadCenters
#print axioms RicciVerification.L1SimultaneousGoodScale.familyBadCenters_subset
#print axioms RicciVerification.L1SimultaneousGoodScale.familyBadCenters_empty
#print axioms RicciVerification.L1SimultaneousGoodScale.familyBadNetMass
#print axioms RicciVerification.L1SimultaneousGoodScale.familyBadNetMass_le_sum
#print axioms RicciVerification.L1SimultaneousGoodScale.actual_regular_family_bad_mass
#print axioms RicciVerification.L1SimultaneousGoodScale.simultaneouslyGood
#print axioms RicciVerification.L1SimultaneousGoodScale.outside_familyBadCenters_good
#print axioms RicciVerification.L1SimultaneousGoodScale.exists_empty_family_good_scale
#print axioms RicciVerification.L1SimultaneousGoodScale.exists_not_bad_family_center
#print axioms RicciVerification.L1SimultaneousGoodScale.exists_simultaneous_good_scale
