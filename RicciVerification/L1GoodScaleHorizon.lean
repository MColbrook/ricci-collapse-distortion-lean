module

public import RicciVerification.L1SimultaneousGoodScale
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A genuine uniform finite horizon for finite-direction good-scale selection.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author
authored the upstream macroscopic packing, actual boundary-net mass and
simultaneous finite-direction drafts and participated in NY planning.
The author is excluded from independent complete-body reviews of this
implementation and ran no Lean, SSH, native checks, logs or Comparator.

The actual cut A stays GLOBAL. The finite direction family G, common
word cost d, B,H,M,L,eta and minimum dyadic level are fixed BEFORE the
constructed horizon F, parent radius R and upper level kmax. Those
three natural numbers are then fixed BEFORE every later cut A,
regularity horizon N and actual parent crossing. The conclusion uses
the actual original boundaryNet and actual source-run charges.

There is NO numerical level-budget premise in the final supplier.
An Archimedean natural choice constructs enough consecutive levels
to exceed a radius-INDEPENDENT bound. The explicit coefficient 248832
is 7776*2^5: abundance contributes 7776*B^10, and the actual outer
energy radius is at most 2R, contributing 2^5*B^5. Thus the uniform
level budget is
248832*card(G)*((L+macroLogWidth M)*chargeOverlapConstant C)*d*B^15/eta,
where C=14*(H+4)+M*d. Every fixed parameter precedes the choice of cuts.

With rho=2^(kmin+J), choose R=(C+d+3)*rho and F=2R.
Then R>=1, 3rho<=R, and R+C*rho+d<=2R=F. Each level in
Ico kmin (kmin+J) has radius at most rho. Hence N>=F pays every
original local/outer horizon, including R<=N and 3rho<=N.
The final selected level is at least kmin and below fixed kmax.
Its actual net center is an actual outgoing parent-boundary start.
For every g in G, both each individual top-band charge and the ENTIRE
unweighted top-band endpoint total (the actual topRunTags cardinality)
are small. This total is the owned finite sum of endpoint charges,
not a run-length weight or an asserted NY non-monotonicity functional.

Empty G is valid: its budget is zero, but the construction still
chooses a nonempty interval of levels and uses actual net nonemptiness
through the parent crossing. No countable-prefix/translated-cut limit,
vanishing-charge subsequence, bad vertical-profile preservation, corona,
nesting, classification or NY endpoint is claimed. This supporting
possibly very large finite horizon is NOT substituted for the original
fixed 14r regularity hypothesis in the endpoint reduction.

The owned actual source geometry, regularity, energy, mass and packing
suppliers retain their separately recorded draft/primary credits.
Canonical Archimedean natural choices retain Mario Carneiro's Apache2
attribution; natural finite intervals retain Yael Dillies'; power order,
real division, finite sums and kernel arithmetic retain the pinned
Lean/Mathlib original contributors' notices, including Jeremy Avigad,
Johannes Hoelzl, Floris van Doorn, Yury Kudryashov and Robert Y. Lewis. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open scoped BigOperators
namespace RicciVerification.L1GoodScaleHorizon
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargePacking
open RicciVerification.L1MacroscopicChargeBands
open RicciVerification.L1BoundaryNetMass
open RicciVerification.L1SimultaneousGoodScale
attribute [local instance] Classical.propDecidable

def spatialCoefficient (H M d : ℕ) : ℕ :=
  14*(H+4)+M*d

def goodParentRadius (H M d rho : ℕ) : ℕ :=
  (spatialCoefficient H M d+d+3)*rho

theorem goodParentRadius_bounds (H M d : ℕ) {rho : ℕ} (hrho : 1≤rho) :
    1≤goodParentRadius H M d rho ∧
      3*rho≤goodParentRadius H M d rho ∧
        spatialCoefficient H M d*rho+d≤goodParentRadius H M d rho := by
  have hthree : 3*rho≤goodParentRadius H M d rho := by
    unfold goodParentRadius
    exact Nat.mul_le_mul_right rho (by omega : 3≤spatialCoefficient H M d+d+3)
  have hd : d≤d*rho := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hrho
  refine ⟨by omega,hthree,?_⟩
  calc
    _≤spatialCoefficient H M d*rho+d*rho := Nat.add_le_add le_rfl hd
    _=(spatialCoefficient H M d+d)*rho := by ring
    _≤(spatialCoefficient H M d+d+3)*rho :=
      Nat.mul_le_mul_right rho (by omega)
    _=_ := rfl

/-- This bound contains no cut, parent, regularity horizon, radius or level set. -/
def levelCountBudget (B d H M L directionCount : ℕ) (eta : ℝ) : ℝ :=
  (248832 : ℝ)*(directionCount : ℝ)*
    ((((L+macroLogWidth M)*chargeOverlapConstant (spatialCoefficient H M d) : ℕ) : ℝ))*
      (d : ℝ)*(B : ℝ)^15/eta

theorem levelCountBudget_nonneg (B d H M L directionCount : ℕ)
    {eta : ℝ} (heta : 0<eta) :
    0≤levelCountBudget B d H M L directionCount eta := by
  unfold levelCountBudget
  positivity

theorem regularBadMassBudget_doubled (B d H M L R rho : ℕ)
    (houter : R+(14*(H+4)+M*d)*rho+d≤2*R) :
    regularBadMassBudget B d H M L R rho≤
      (32 : ℝ)*
        ((((L+macroLogWidth M)*chargeOverlapConstant (spatialCoefficient H M d) : ℕ) : ℝ))*
          (d : ℝ)*(B : ℝ)^5*(R : ℝ)^5 := by
  have hcast : ((R+(14*(H+4)+M*d)*rho+d : ℕ) : ℝ)≤2*(R : ℝ) := by
    exact_mod_cast houter
  have hpow := pow_le_pow_left₀
    (Nat.cast_nonneg (R+(14*(H+4)+M*d)*rho+d)) hcast 5
  let coeff : ℝ :=
    ((((L+macroLogWidth M)*chargeOverlapConstant (spatialCoefficient H M d) : ℕ) : ℝ))*
      (d : ℝ)*(B : ℝ)^5
  have hcoeff : 0≤coeff := by dsimp only [coeff];positivity
  calc
    _=coeff*(((R+(14*(H+4)+M*d)*rho+d : ℕ) : ℝ)^5) := by
      rfl
    _≤coeff*(2*(R : ℝ))^5 := mul_le_mul_of_nonneg_left hpow hcoeff
    _=_ := by dsimp only [coeff];ring

/-- Actual family level threshold is uniformly bounded after the R^5 cancellation. -/
theorem familyLevelBudget_le (B d H M L directionCount R rho : ℕ)
    {eta : ℝ} (heta : 0<eta) (hR : 1≤R)
    (houter : R+(14*(H+4)+M*d)*rho+d≤2*R) :
    (7776*(B : ℝ)^10*((directionCount : ℝ)*regularBadMassBudget B d H M L R rho))/
      (eta*(R : ℝ)^5)≤levelCountBudget B d H M L directionCount eta := by
  have hRpos : (0 : ℝ)<R := by exact_mod_cast (show 0<R by omega)
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<eta*(R : ℝ)^5)).mpr
  have hbudget := regularBadMassBudget_doubled B d H M L R rho houter
  have hmul := mul_le_mul_of_nonneg_left hbudget
    (by positivity : (0 : ℝ)≤7776*(B : ℝ)^10*(directionCount : ℝ))
  have hcancel :
      levelCountBudget B d H M L directionCount eta*(eta*(R : ℝ)^5)=
        ((248832 : ℝ)*(directionCount : ℝ)*
          ((((L+macroLogWidth M)*chargeOverlapConstant (spatialCoefficient H M d) : ℕ) : ℝ))*
            (d : ℝ)*(B : ℝ)^15)*(R : ℝ)^5 := by
    unfold levelCountBudget
    rw [←mul_assoc,div_mul_cancel₀ _ heta.ne']
  calc
    _=(7776*(B : ℝ)^10*(directionCount : ℝ))*
      regularBadMassBudget B d H M L R rho := by ring
    _≤(7776*(B : ℝ)^10*(directionCount : ℝ))*
      ((32 : ℝ)*
        ((((L+macroLogWidth M)*chargeOverlapConstant (spatialCoefficient H M d) : ℕ) : ℝ))*
          (d : ℝ)*(B : ℝ)^5*(R : ℝ)^5) := hmul
    _=_ := by rw [hcancel];ring


/-- Outside the actual family union, the ENTIRE unweighted top-band
endpoint charge is small for each g, not merely each individual scale. -/
theorem outside_familyBadCenters_total_lt
    (A G : Finset (Point 2)) (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2))
    (a : Point 2) (ha : a∈S)
    (hgood : a∉familyBadCenters A G hproj H M L eta k S) :
    ∀(g : Point 2) (hg : g∈G),
      ((topRunTags A g (hproj g hg) a H M (2^k) L).card : ℝ)<
        eta*(((2^k : ℕ) : ℝ)^5) := by
  intro g hg
  apply lt_of_not_ge
  intro hlarge
  have hbad : a∈badMacroscopicCenters A g (hproj g hg) H M L eta k S :=
    Finset.mem_filter.mpr ⟨ha,hlarge⟩
  exact hgood ((mem_familyBadCenters A G hproj H M L eta k S a).mpr
    ⟨g,hg,hbad⟩)

/-- Once the radius-independent interval length is chosen, every later cut
uses exactly the paid actual geometric supplier and every horizon is derived. -/
theorem good_scale_from_long_interval
    {A G : Finset (Point 2)} {B N d H M L kmin J : ℕ}
    (hreg : SourceRegularThrough A B N)
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (hword : ∀g∈G,g∈wordBall 2 d)
    (hM : 1≤M) (hJ : 1≤J) {eta : ℝ} (heta : 0<eta)
    (hlength : levelCountBudget B d H M L G.card eta<(J : ℝ))
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A)
    (hN : 2*goodParentRadius H M d (2^(kmin+J))≤N) :
    let R := goodParentRadius H M d (2^(kmin+J))
    ∃k∈Finset.Ico kmin (kmin+J),∃a∈boundaryNet A parent R k,
      a∈A ∧ a∈leftWordBall parent R ∧ (∃t : Letter 2,a*t.value∉A) ∧
        simultaneouslyGood A G hproj a H M L k eta ∧
          ∀(g : Point 2) (hg : g∈G),
            ((topRunTags A g (hproj g hg) a H M (2^k) L).card : ℝ)<
              eta*(((2^k : ℕ) : ℝ)^5) := by
  let rho : ℕ := 2^(kmin+J)
  let R : ℕ := goodParentRadius H M d rho
  let K : Finset ℕ := Finset.Ico kmin (kmin+J)
  change ∃k∈K,∃a∈boundaryNet A parent R k,
    a∈A ∧ a∈leftWordBall parent R ∧ (∃t : Letter 2,a*t.value∉A) ∧
      simultaneouslyGood A G hproj a H M L k eta ∧
        ∀(g : Point 2) (hg : g∈G),
          ((topRunTags A g (hproj g hg) a H M (2^k) L).card : ℝ)<
            eta*(((2^k : ℕ) : ℝ)^5)
  have hrho : 1≤rho := by
    have hp : 0<rho := by dsimp only [rho];positivity
    omega
  have hgeom := goodParentRadius_bounds H M d hrho
  have hR : 1≤R := hgeom.1
  have hRN : R≤N := (show R≤2*R by omega).trans hN
  have hcoverN : 3*rho≤N := hgeom.2.1.trans hRN
  have houter : R+(14*(H+4)+M*d)*rho+d≤2*R := by
    have hsmall := hgeom.2.2
    change (14*(H+4)+M*d)*rho+d≤R at hsmall
    omega
  have houterN : R+(14*(H+4)+M*d)*rho+d≤N := houter.trans hN
  have hradii : ∀k∈K,2^k≤rho := by
    intro k hk
    have hh := Finset.mem_Ico.mp hk
    change (2 : ℕ)^k≤2^(kmin+J)
    exact pow_le_pow_right₀ (by decide : (1 : ℕ)≤2) hh.2.le
  have hcard : (K.card : ℝ)=(J : ℝ) := by dsimp only [K];simp
  have hbound := familyLevelBudget_le B d H M L G.card R rho heta hR houter
  have hlevels :
      (7776*(B : ℝ)^10*((G.card : ℝ)*regularBadMassBudget B d H M L R rho))/
        (eta*(R : ℝ)^5)<(K.card : ℝ) := by
    calc
      _≤levelCountBudget B d H M L G.card eta := hbound
      _<(J : ℝ) := hlength
      _=(K.card : ℝ) := hcard.symm
  obtain ⟨k,hk,a,haNet,hnot⟩ := exists_not_bad_family_center
    (H:=H) (M:=M) (L:=L) (R:=R) (rho:=rho)
    hreg hproj hword parent s ha has hR hRN hcoverN hM K hradii houterN heta hlevels
  have hdata := (boundaryNet_spec A parent R k).1 a haNet
  refine ⟨k,hk,a,haNet,hdata.1,hdata.2.1,hdata.2.2,?_,?_⟩
  · exact outside_familyBadCenters_good A G hproj H M L eta k
      (boundaryNet A parent R k) a haNet hnot
  · exact outside_familyBadCenters_total_lt A G hproj H M L eta k
      (boundaryNet A parent R k) a haNet hnot

/-- F, R and kmax precede ALL cuts A, horizons N and actual parent crossings.
There is no assumed numerical level budget or assumed good center. -/
theorem exists_uniform_good_scale_horizon
    (B H M L d kmin : ℕ) (_hB : 1≤B) (hM : 1≤M) (_hd : 1≤d)
    (G : Finset (Point 2))
    (hproj : ∀g∈G,g.x≠0 ∨ g.y≠0)
    (hword : ∀g∈G,g∈wordBall 2 d)
    {eta : ℝ} (heta : 0<eta) :
    ∃F R kmax : ℕ,1≤F ∧ 1≤R ∧ R≤F ∧ kmin<kmax ∧
      ∀(A : Finset (Point 2)) (N : ℕ),F≤N → SourceRegularThrough A B N →
        ∀(parent : Point 2) (s : Letter 2),parent∈A → parent*s.value∉A →
          ∃k : ℕ,kmin≤k ∧ k<kmax ∧
            ∃a∈boundaryNet A parent R k,
              a∈A ∧ a∈leftWordBall parent R ∧ (∃t : Letter 2,a*t.value∉A) ∧
                simultaneouslyGood A G hproj a H M L k eta ∧
                  ∀(g : Point 2) (hg : g∈G),
                    ((topRunTags A g (hproj g hg) a H M (2^k) L).card : ℝ)<
                      eta*(((2^k : ℕ) : ℝ)^5) := by
  have hbudget0 := levelCountBudget_nonneg B d H M L G.card heta
  obtain ⟨J,hJlarge⟩ := exists_nat_gt (levelCountBudget B d H M L G.card eta+1)
  have hJ : 1≤J := by
    have hJpos : (0 : ℝ)<J := by linarith only [hbudget0,hJlarge]
    have hJnat : 0<J := by exact_mod_cast hJpos
    omega
  have hlength : levelCountBudget B d H M L G.card eta<(J : ℝ) := by
    linarith only [hJlarge]
  let rho : ℕ := 2^(kmin+J)
  let R : ℕ := goodParentRadius H M d rho
  let F : ℕ := 2*R
  have hrho : 1≤rho := by
    have hp : 0<rho := by dsimp only [rho];positivity
    omega
  have hgeom := goodParentRadius_bounds H M d hrho
  have hR : 1≤R := hgeom.1
  have hF : 1≤F := by dsimp only [F];omega
  have hRF : R≤F := by dsimp only [F];omega
  refine ⟨F,R,kmin+J,hF,hR,hRF,by omega,?_⟩
  intro A N hFN hreg parent s ha has
  have hN : 2*goodParentRadius H M d (2^(kmin+J))≤N := hFN
  obtain ⟨k,hk,a,haNet,hdata⟩ := good_scale_from_long_interval
    (H:=H) (M:=M) (L:=L) (d:=d) (kmin:=kmin) (J:=J)
    hreg hproj hword hM hJ heta hlength parent s ha has hN
  have hkBounds := Finset.mem_Ico.mp hk
  exact ⟨k,hkBounds.1,hkBounds.2,a,haNet,hdata⟩

end
end RicciVerification.L1GoodScaleHorizon

#print axioms RicciVerification.L1GoodScaleHorizon.spatialCoefficient
#print axioms RicciVerification.L1GoodScaleHorizon.goodParentRadius
#print axioms RicciVerification.L1GoodScaleHorizon.goodParentRadius_bounds
#print axioms RicciVerification.L1GoodScaleHorizon.levelCountBudget
#print axioms RicciVerification.L1GoodScaleHorizon.levelCountBudget_nonneg
#print axioms RicciVerification.L1GoodScaleHorizon.regularBadMassBudget_doubled
#print axioms RicciVerification.L1GoodScaleHorizon.familyLevelBudget_le
#print axioms RicciVerification.L1GoodScaleHorizon.outside_familyBadCenters_total_lt
#print axioms RicciVerification.L1GoodScaleHorizon.good_scale_from_long_interval
#print axioms RicciVerification.L1GoodScaleHorizon.exists_uniform_good_scale_horizon
