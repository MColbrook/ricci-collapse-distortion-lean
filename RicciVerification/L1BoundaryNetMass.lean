module

public import RicciVerification.L1MacroscopicChargePacking
public import RicciVerification.L1WordEnergyCover
public import RicciVerification.L1RegularBoundaryPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual lower mass of separated boundary nets for regular finite H5 cuts.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author
participated in the actual source energy, boundary-packing, run-charge
and NY planning and authored the upstream macroscopic packing draft.
The author is excluded from independent complete-body reviews of this
implementation and ran no Lean, SSH, native checks, logs or Comparator.

The GLOBAL finite cut A is fixed. Energy counts every signed source
letter at every starting point, including starts OUTSIDE A. The actual
boundaryNet consists of starts INSIDE A with an outgoing crossing.
An incoming edge is therefore reversed at its inside endpoint, with the
actual noncommutative order and actual Letter.reverse. That endpoint
can lie one word step beyond the original parent ball.

Consequently energy at radius R is covered by the actual net in radius
R+1, at local radius 2*2^k+1, hence 3*2^k. For the original radius-R net,
the directly covered energy has radius R-1. This one-unit boundary
allowance is retained, not silently dropped. At R>=2, comparison with
R/2 gives the exact uniform mass coefficient 32*3^5=7776. At R=1,
the actual parent crossing gives a nonempty net. B>=1 is DERIVED from
that crossing and the genuine scale-one universal upper-energy clause.

The resulting original-net mass is at least R^5/(7776*B^10) at EVERY
dyadic radius whose threefold radius is within the regularity horizon.
Summing over a finite set of levels gives actual abundance. Combining
this derived abundance with the already proved actual bad-center
packing produces a genuine center/level outside the DEFINED bad set
when the number of levels exceeds the explicit budget. The conclusion
then pays every individual actual top-band charge for ONE fixed g.

All anchors, all signed letters, all original source orbit classes and
all actual global run scales are retained. There is no truncation of A
before computing run scales, no orbit-representative assumption, no
Carleson/abundance/good-center premise, and no profile-preservation or
all-direction conclusion. No corona/nesting, localization preserving
a bad vertical profile, qualitative classification or NY endpoint is
asserted. The finite-level numerical budget is an explicit hypothesis,
not a claim that a useful family of levels automatically satisfies it.

The owned finite-cover, actual maximal-net, regularity and source-charge
suppliers retain their separately credited authorship. Canonical finite
sums, filters, nonnegative cover counting, group inversion, power order,
casts and kernel arithmetic retain the pinned Lean/Mathlib contributors'
Apache2 attribution, including Mario Carneiro, Jeremy Avigad, Johannes
Hoelzl, Floris van Doorn, Yury Kudryashov, Robert Y. Lewis and Yael Dillies. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open scoped BigOperators
namespace RicciVerification.L1BoundaryNetMass
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargePacking
open RicciVerification.L1MacroscopicChargeBands
attribute [local instance] Classical.propDecidable

theorem letter_value_mem_one_ball {m : ℕ} (s : Letter m) :
    s.value∈wordBall m 1 := by
  exact ⟨[s],by simp,by simp⟩

theorem mem_actualBoundaryStarts_iff (A : Finset (Point 2)) (parent a : Point 2)
    (R : ℕ) :
    a∈actualBoundaryStarts A parent R ↔
      a∈A ∧ a∈leftWordBall parent R ∧ ∃s : Letter 2,a*s.value∉A := by
  simp only [actualBoundaryStarts,Finset.mem_filter,Finset.mem_inter]
  constructor
  · rintro ⟨⟨ha,hball⟩,hs⟩
    exact ⟨ha,hball,hs⟩
  · rintro ⟨ha,hball,hs⟩
    exact ⟨⟨ha,hball⟩,hs⟩

/-- These include BOTH inside and outside starts of nonzero signed edges. -/
def positiveEnergyStarts (A : Finset (Point 2)) (parent : Point 2) (R : ℕ) :
    Finset (Point 2) :=
  (leftWordBall parent R).filter
    (fun x => ∃s : Letter 2,cutIndicator A (x*s.value)≠cutIndicator A x)

theorem local_energy_eq_positive_starts_sum (A : Finset (Point 2))
    (parent : Point 2) (R : ℕ) :
    leftHorizontalEnergy (cutIndicator A) parent R=
      ∑x∈positiveEnergyStarts A parent R,
        ∑s : Letter 2,‖cutIndicator A (x*s.value)-cutIndicator A x‖ := by
  unfold leftHorizontalEnergy positiveEnergyStarts
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hnot
  apply Finset.sum_eq_zero
  intro s _hs
  have heq : cutIndicator A (x*s.value)=cutIndicator A x := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hx,s,hne⟩)
  rw [heq,sub_self,norm_zero]

/-- The inside endpoint of an incoming edge may require the R+1 ball. -/
theorem positive_start_near_actual_boundary (A : Finset (Point 2))
    (parent : Point 2) (R : ℕ) {x : Point 2}
    (hx : x∈positiveEnergyStarts A parent R) :
    ∃y∈actualBoundaryStarts A parent (R+1),y⁻¹*x∈wordBall 2 1 := by
  obtain ⟨hxball,s,hdiff⟩ := Finset.mem_filter.mp hx
  by_cases hxA : x∈A
  · have hout : x*s.value∉A := by
      intro hxs
      apply hdiff
      simp [cutIndicator,hxA,hxs]
    have hxlarge : x∈leftWordBall parent (R+1) := by
      apply (mem_leftWordBall parent x).mpr
      exact wordBall_mono (by omega : R≤R+1)
        ((mem_leftWordBall parent x).mp hxball)
    refine ⟨x,(mem_actualBoundaryStarts_iff A parent x (R+1)).mpr
      ⟨hxA,hxlarge,s,hout⟩,?_⟩
    simpa only [inv_mul_cancel] using one_mem_wordBall 2 1
  · have hxs : x*s.value∈A := by
      by_contra hout
      apply hdiff
      simp [cutIndicator,hxA,hout]
    have hyball : x*s.value∈leftWordBall parent (R+1) := by
      apply (mem_leftWordBall parent (x*s.value)).mpr
      have hword := mul_mem_wordBall
        ((mem_leftWordBall parent x).mp hxball) (letter_value_mem_one_ball s)
      simpa only [mul_assoc] using hword
    have hyout : (x*s.value)*s.reverse.value∉A := by
      simpa only [Letter.value_reverse,mul_inv_cancel_right] using hxA
    refine ⟨x*s.value,(mem_actualBoundaryStarts_iff A parent (x*s.value) (R+1)).mpr
      ⟨hxs,hyball,s.reverse,hyout⟩,?_⟩
    simpa [mul_inv_rev,mul_assoc] using
      inv_mem_wordBall (letter_value_mem_one_ball s)

theorem positive_starts_boundaryNet_cover (A : Finset (Point 2))
    (parent : Point 2) (R k : ℕ) :
    ∀x∈positiveEnergyStarts A parent R,
      ∃a∈boundaryNet A parent (R+1) k,
        x∈leftWordBall a (2*2^k+1) := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := positive_start_near_actual_boundary A parent R hx
  obtain ⟨a,ha,hay⟩ := (boundaryNet_spec A parent (R+1) k).2.2 y hy
  refine ⟨a,ha,(mem_leftWordBall a x).mpr ?_⟩
  have hword := mul_mem_wordBall hay hyx
  simpa only [mul_assoc,mul_inv_cancel_left] using hword

/-- Exact coefficient-one energy cover; signed-letter multiplicities are retained. -/
theorem boundaryNet_energy_cover (A : Finset (Point 2))
    (parent : Point 2) (R k : ℕ) :
    leftHorizontalEnergy (cutIndicator A) parent R≤
      ∑a∈boundaryNet A parent (R+1) k,
        leftHorizontalEnergy (cutIndicator A) a (2*2^k+1) := by
  rw [local_energy_eq_positive_starts_sum A parent R]
  exact finite_cover_nonnegative_sum
    (positiveEnergyStarts A parent R) (boundaryNet A parent (R+1) k)
    (fun a => leftWordBall a (2*2^k+1))
    (fun x => ∑s : Letter 2,‖cutIndicator A (x*s.value)-cutIndicator A x‖)
    (fun x => Finset.sum_nonneg (fun _s _hs => norm_nonneg _))
    (positive_starts_boundaryNet_cover A parent R k)

theorem boundaryNet_energy_cover_three (A : Finset (Point 2))
    (parent : Point 2) (R k : ℕ) :
    leftHorizontalEnergy (cutIndicator A) parent R≤
      ∑a∈boundaryNet A parent (R+1) k,
        leftHorizontalEnergy (cutIndicator A) a (3*2^k) := by
  have hpow : 0<(2 : ℕ)^k := pow_pos (by decide) k
  calc
    _≤∑a∈boundaryNet A parent (R+1) k,
      leftHorizontalEnergy (cutIndicator A) a (2*2^k+1) :=
        boundaryNet_energy_cover A parent R k
    _≤_ := Finset.sum_le_sum (fun a _ha =>
      leftHorizontalEnergy_mono (cutIndicator A) a (by omega : 2*2^k+1≤3*2^k))

theorem boundaryNet_inner_energy_cover (A : Finset (Point 2))
    (parent : Point 2) {R : ℕ} (hR : 1≤R) (k : ℕ) :
    leftHorizontalEnergy (cutIndicator A) parent (R-1)≤
      ∑a∈boundaryNet A parent R k,
        leftHorizontalEnergy (cutIndicator A) a (3*2^k) := by
  have h := boundaryNet_energy_cover_three A parent (R-1) k
  simpa only [show R-1+1=R by omega] using h

theorem boundaryNet_nonempty_of_crossing (A : Finset (Point 2))
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (R k : ℕ) :
    (boundaryNet A parent R k).Nonempty := by
  have hp : parent∈actualBoundaryStarts A parent R := by
    apply (mem_actualBoundaryStarts_iff A parent parent R).mpr
    refine ⟨ha,?_,s,has⟩
    apply (mem_leftWordBall parent parent).mpr
    simpa only [inv_mul_cancel] using one_mem_wordBall 2 R
  obtain ⟨a,haNet,_hnear⟩ := (boundaryNet_spec A parent R k).2.2 parent hp
  exact ⟨a,haNet⟩

/-- Scale-one positivity of the coefficient is derived from actual crossing energy. -/
theorem regular_coefficient_pos_of_crossing
    {A : Finset (Point 2)} {B N : ℕ} (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hN : 1≤N) : 1≤B := by
  by_contra hnot
  have hB : B=0 := by omega
  have hu := hreg.2.2.1 parent 1 (by decide) hN
  have hl := crossing_local_cut_energy_one_le A parent s ha has 1
  norm_num only [hB,Nat.cast_zero,zero_pow,one_pow,zero_mul] at hu
  linarith only [hl,hu]

theorem boundaryNet_mass_inner
    {A : Finset (Point 2)} {B N R : ℕ} (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 2≤R) (hRN : R≤N)
    (k : ℕ) (hkN : 3*2^k≤N) :
    (R-1)^5≤243*B^10*(boundaryNet A parent R k).card*(2^k)^5 := by
  have hscale : 1≤3*2^k := by
    have hp : 0<3*(2 : ℕ)^k := by positivity
    omega
  have hlo := hreg.2.2.2 parent s ha has (R-1) (by omega) (by omega)
  have hcover := boundaryNet_inner_energy_cover A parent (by omega : 1≤R) k
  have hsum :
      (∑a∈boundaryNet A parent R k,
        leftHorizontalEnergy (cutIndicator A) a (3*2^k))≤
      ((boundaryNet A parent R k).card : ℝ)*(B : ℝ)^5*
        (((3*2^k : ℕ) : ℝ)^5) := by
    calc
      _≤∑_a∈boundaryNet A parent R k,
        (B : ℝ)^5*(((3*2^k : ℕ) : ℝ)^5) :=
          Finset.sum_le_sum (fun a _ha => hreg.2.2.1 a (3*2^k) hscale hkN)
      _=_ := by simp;ring
  have hfinal : (((R-1 : ℕ) : ℝ)^5)≤
      (243 : ℝ)*(B : ℝ)^10*((boundaryNet A parent R k).card : ℝ)*
        ((((2^k : ℕ) : ℝ))^5) := by
    calc
      _≤(B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) parent (R-1) := hlo
      _≤(B : ℝ)^5*(∑a∈boundaryNet A parent R k,
        leftHorizontalEnergy (cutIndicator A) a (3*2^k)) :=
          mul_le_mul_of_nonneg_left hcover (by positivity)
      _≤(B : ℝ)^5*(((boundaryNet A parent R k).card : ℝ)*(B : ℝ)^5*
        (((3*2^k : ℕ) : ℝ)^5)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _=_ := by norm_num only [Nat.cast_mul,Nat.cast_ofNat];ring
  exact_mod_cast hfinal

/-- Genuine original-parent net abundance, including the closed R=1 endpoint. -/
theorem boundaryNet_mass
    {A : Finset (Point 2)} {B N R : ℕ} (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (k : ℕ) (hkN : 3*2^k≤N) :
    R^5≤7776*B^10*(boundaryNet A parent R k).card*(2^k)^5 := by
  by_cases hRtwo : 2≤R
  · have hinner := boundaryNet_mass_inner hreg parent s ha has hRtwo hRN k hkN
    have hcompare : R≤2*(R-1) := by omega
    calc
      _≤(2*(R-1))^5 := Nat.pow_le_pow_left hcompare 5
      _=32*(R-1)^5 := by ring
      _≤32*(243*B^10*(boundaryNet A parent R k).card*(2^k)^5) :=
        Nat.mul_le_mul_left 32 hinner
      _=_ := by ring
  · have hRone : R=1 := by omega
    subst R
    have hB : 0<B := by
      have hb := regular_coefficient_pos_of_crossing hreg parent s ha has (by omega : 1≤N)
      omega
    have hcard : 0<(boundaryNet A parent 1 k).card :=
      Finset.card_pos.mpr (boundaryNet_nonempty_of_crossing A parent s ha has 1 k)
    have hpow : 0<(2 : ℕ)^k := pow_pos (by decide) k
    norm_num only [one_pow]
    exact Nat.succ_le_of_lt (by positivity)

theorem boundaryNet_mass_div
    {A : Finset (Point 2)} {B N R : ℕ} (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (k : ℕ) (hkN : 3*2^k≤N) :
    (R : ℝ)^5/(7776*(B : ℝ)^10)≤
      ((boundaryNet A parent R k).card : ℝ)*(((2^k : ℕ) : ℝ)^5) := by
  have hB : 0<(B : ℝ) := by
    have hb := regular_coefficient_pos_of_crossing hreg parent s ha has (hR.trans hRN)
    exact_mod_cast (show 0<B by omega)
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<7776*(B : ℝ)^10)).mpr
  have hcast : (R : ℝ)^5≤
      (7776 : ℝ)*(B : ℝ)^10*((boundaryNet A parent R k).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5) := by
    exact_mod_cast boundaryNet_mass hreg parent s ha has hR hRN k hkN
  calc
    _≤(7776 : ℝ)*(B : ℝ)^10*((boundaryNet A parent R k).card : ℝ)*
      (((2^k : ℕ) : ℝ)^5) := hcast
    _=_ := by ring

def boundaryNetMass (A : Finset (Point 2)) (parent : Point 2)
    (R : ℕ) (K : Finset ℕ) : ℝ :=
  ∑k∈K,((boundaryNet A parent R k).card : ℝ)*(((2^k : ℕ) : ℝ)^5)

theorem boundaryNet_multiscale_mass
    {A : Finset (Point 2)} {B N R : ℕ} (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (K : Finset ℕ) (hscale : ∀k∈K,3*2^k≤N) :
    (K.card : ℝ)*(R : ℝ)^5≤7776*(B : ℝ)^10*boundaryNetMass A parent R K := by
  calc
    _=∑_k∈K,(R : ℝ)^5 := by simp
    _≤∑k∈K,(7776 : ℝ)*(B : ℝ)^10*
      ((boundaryNet A parent R k).card : ℝ)*(((2^k : ℕ) : ℝ)^5) := by
        apply Finset.sum_le_sum
        intro k hk
        exact_mod_cast boundaryNet_mass hreg parent s ha has hR hRN k (hscale k hk)
    _=_ := by
      unfold boundaryNetMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      ring

def badBoundaryNetMass (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (parent : Point 2)
    (H M L R : ℕ) (eta : ℝ) (K : Finset ℕ) : ℝ :=
  ∑k∈K,((badMacroscopicCenters A g hg H M L eta k
    (boundaryNet A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5)

/-- Actual universal-center upper-energy budget for the explicit outer ball. -/
def regularBadMassBudget (B d H M L R rho : ℕ) : ℝ :=
  ((((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ))*
    (d : ℝ)*(B : ℝ)^5*
      (((R+(14*(H+4)+M*d)*rho+d : ℕ) : ℝ)^5)

theorem actual_regular_bad_net_mass
    {A : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N) (hM : 1≤M)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (parent : Point 2) (hR : 1≤R) (K : Finset ℕ)
    (hradii : ∀k∈K,2^k≤rho)
    (hN : R+(14*(H+4)+M*d)*rho+d≤N) (eta : ℝ) :
    eta*badBoundaryNetMass A g hg parent H M L R eta K≤
      regularBadMassBudget B d H M L R rho := by
  have h := regular_bad_macroscopic_centers_weighted
    (H:=H) (M:=M) (L:=L) (R:=R) (rho:=rho)
    hreg hM g hg hword parent K (fun k => boundaryNet A parent R k)
    (fun k _hk => (boundaryNet_spec A parent R k).2.1)
    (fun k _hk a ha => ((boundaryNet_spec A parent R k).1 a ha).2.1)
    hradii (by omega) hN eta
  simpa only [badBoundaryNetMass,regularBadMassBudget] using h

/-- Abundance plus actual packing constructs a center outside the defined bad set.
The level-count threshold contains only the displayed geometric/regularity data. -/
theorem exists_not_bad_boundary_center
    {A : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (hcoverN : 3*rho≤N) (hM : 1≤M)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (houterN : R+(14*(H+4)+M*d)*rho+d≤N)
    {eta : ℝ} (heta : 0<eta)
    (hlevels :
      (7776*(B : ℝ)^10*regularBadMassBudget B d H M L R rho)/
        (eta*(R : ℝ)^5)<(K.card : ℝ)) :
    ∃k∈K,∃a∈boundaryNet A parent R k,
      a∉badMacroscopicCenters A g hg H M L eta k (boundaryNet A parent R k) := by
  by_contra hnone
  have heq (k : ℕ) (hk : k∈K) :
      badMacroscopicCenters A g hg H M L eta k (boundaryNet A parent R k)=
        boundaryNet A parent R k := by
    apply Finset.ext
    intro a
    constructor
    · intro hbad
      exact (Finset.mem_filter.mp hbad).1
    · intro haNet
      by_contra hnot
      exact hnone ⟨k,hk,a,haNet,hnot⟩
  have hmassEq : badBoundaryNetMass A g hg parent H M L R eta K=
      boundaryNetMass A parent R K := by
    unfold badBoundaryNetMass boundaryNetMass
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq k hk]
  have hlower := boundaryNet_multiscale_mass hreg parent s ha has hR hRN K
    (fun k hk => (Nat.mul_le_mul_left 3 (hradii k hk)).trans hcoverN)
  have hupper := actual_regular_bad_net_mass
    (H:=H) (M:=M) (L:=L) (R:=R) (rho:=rho)
    hreg hM g hg hword parent hR K hradii houterN eta
  rw [hmassEq] at hupper
  have hRpos : (0 : ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hsize : 7776*(B : ℝ)^10*regularBadMassBudget B d H M L R rho<
      (K.card : ℝ)*(eta*(R : ℝ)^5) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ)<eta*(R : ℝ)^5)).mp hlevels
  have hcombined : (K.card : ℝ)*(eta*(R : ℝ)^5)≤
      7776*(B : ℝ)^10*regularBadMassBudget B d H M L R rho := by
    calc
      _=eta*((K.card : ℝ)*(R : ℝ)^5) := by ring
      _≤eta*(7776*(B : ℝ)^10*boundaryNetMass A parent R K) :=
        mul_le_mul_of_nonneg_left hlower heta.le
      _=(7776*(B : ℝ)^10)*(eta*boundaryNetMass A parent R K) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hupper (by positivity)
  exact (not_lt_of_ge hcombined) hsize

/-- The constructed center is an actual parent boundary start and EVERY
individual actual top-band charge there is strictly below eta*r^5. -/
theorem exists_good_boundary_center
    {A : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N)
    (parent : Point 2) (s : Letter 2) (ha : parent∈A)
    (has : parent*s.value∉A) (hR : 1≤R) (hRN : R≤N)
    (hcoverN : 3*rho≤N) (hM : 1≤M)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    (houterN : R+(14*(H+4)+M*d)*rho+d≤N)
    {eta : ℝ} (heta : 0<eta)
    (hlevels :
      (7776*(B : ℝ)^10*regularBadMassBudget B d H M L R rho)/
        (eta*(R : ℝ)^5)<(K.card : ℝ)) :
    ∃k∈K,∃a∈boundaryNet A parent R k,
      a∈A ∧ a∈leftWordBall parent R ∧ (∃t : Letter 2,a*t.value∉A) ∧
        ∀j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L,
          (localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j : ℝ)<
            eta*(((2^k : ℕ) : ℝ)^5) := by
  obtain ⟨k,hk,a,haNet,hgood⟩ := exists_not_bad_boundary_center
    hreg parent s ha has hR hRN hcoverN hM g hg hword K hradii houterN heta hlevels
  have hdata := (boundaryNet_spec A parent R k).1 a haNet
  refine ⟨k,hk,a,haNet,hdata.1,hdata.2.1,hdata.2.2,?_⟩
  intro j hj
  exact not_bad_center_top_charge_lt A g hg H M L eta k
    (boundaryNet A parent R k) a haNet hgood j hj

end
end RicciVerification.L1BoundaryNetMass

#print axioms RicciVerification.L1BoundaryNetMass.letter_value_mem_one_ball
#print axioms RicciVerification.L1BoundaryNetMass.mem_actualBoundaryStarts_iff
#print axioms RicciVerification.L1BoundaryNetMass.positiveEnergyStarts
#print axioms RicciVerification.L1BoundaryNetMass.local_energy_eq_positive_starts_sum
#print axioms RicciVerification.L1BoundaryNetMass.positive_start_near_actual_boundary
#print axioms RicciVerification.L1BoundaryNetMass.positive_starts_boundaryNet_cover
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_energy_cover
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_energy_cover_three
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_inner_energy_cover
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_nonempty_of_crossing
#print axioms RicciVerification.L1BoundaryNetMass.regular_coefficient_pos_of_crossing
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_mass_inner
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_mass
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_mass_div
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNetMass
#print axioms RicciVerification.L1BoundaryNetMass.boundaryNet_multiscale_mass
#print axioms RicciVerification.L1BoundaryNetMass.badBoundaryNetMass
#print axioms RicciVerification.L1BoundaryNetMass.regularBadMassBudget
#print axioms RicciVerification.L1BoundaryNetMass.actual_regular_bad_net_mass
#print axioms RicciVerification.L1BoundaryNetMass.exists_not_bad_boundary_center
#print axioms RicciVerification.L1BoundaryNetMass.exists_good_boundary_center
