module

public import RicciVerification.L1MacroscopicChargeBands
public import RicciVerification.L1CoarseOverlap
public import RicciVerification.L1RegularBoundaryPacking
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual finite multiscale packing of macroscopic fixed-direction run charges.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author
participated in upstream runs, source directions, actual word packing,
continuum-sampling and NY band planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

The cut A and projected generator g are FIXED across every scale and
anchor. Every sourceRunScale below is computed from the ORIGINAL global
A, never from a truncated cut. The actual sourceOrbitRunTags are filtered
only to decide which endpoint incidences are counted. All anchors and
all projected orbits/parity classes remain present.

At dyadic radius 2^k, the actual top band is precisely the high filter
from L1MacroscopicChargeBands, inside range(log2(2*M*2^k)+1).
A fixed endpoint of global run scale j can occur in such bands for at
most L+log2(2*M)+1 values of k. This follows from actual power/log
inequalities and finite interval counting, not a Carleson hypothesis.

For WordSeparated (2^k) centers, actual word-ball volume packing gives
a fixed overlap coefficient 2*32^6*3^5*(C+1)^6 for radius C*2^k.
The actual orbit endpoint region has C=14*(H+4)+M*d when g has word
cost d. Centers in a parent ball of radius R and radii at most rho
place every charged endpoint in the explicit outer ball R+C*rho.
Finite incidence reindexing then bounds the TOTAL top-band endpoint
charge by bandwidth times overlap times the number of actual g-crossings
in that outer ball, independently of the number of levels in K.

Large-charge centers are DEFINED by their actual charge exceeding
eta*(2^k)^5; no smallness is presumed. The resulting packing bound is
conditional on this definition only, not on an asserted endpoint
multiplicity or packing conclusion. A further regularity corollary
uses exactly the universal-center upper-energy clause and the explicit
outer-plus-word-cost horizon. An actual separated boundary net is also
constructed from the owned finite maximal-net theorem. No coherent
dyadic nesting or corona structure is claimed.

Outside the defined bad set, each individual top-band charge is also
proved small. No useful abundance of such good centers is concluded.
Paid here: finite dyadic endpoint multiplicity, actual separated-ball
overlap, parent localization, and large-charge packing for one fixed g.
Unpaid: quantitative good-region/top-band smallness suitable for NY,
all-direction averaging/corona assembly, and the NY endpoint itself.
No length-weighted endpoint budget is substituted for endpoint counts.
The owned source suppliers retain their explicit draft/primary credits.
Canonical finite sums, filters, disjoint unions, interval cardinality,
natural logarithms, powers and group cancellation retain the pinned
Lean/Mathlib Apache2 original-author attribution, including Mario
Carneiro, Jeremy Avigad, Johannes Holzl, Robert Y. Lewis, Floris van
Doorn, Yury Kudryashov and Yael Dillies. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open scoped BigOperators
namespace RicciVerification.L1MacroscopicChargePacking
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargeBands
open RicciVerification.L1SampledBadTriplesAverage
attribute [local instance] Classical.propDecidable

def chargeOverlapConstant (C : ℕ) : ℕ :=
  2*32^6*3^5*(C+1)^6

def macroLogWidth (M : ℕ) : ℕ := Nat.log2 (2*M)+1

def highLevels (K : Finset ℕ) (M L j : ℕ) : Finset ℕ :=
  K.filter (fun k => j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L)

theorem separated_ball_overlap_card (C : ℕ) {r : ℕ} (hr : 1≤r)
    (S : Finset (Point 2)) (hsep : WordSeparated r S) (q : Point 2) :
    (S.filter (fun a => q∈leftWordBall a (C*r))).card≤chargeOverlapConstant C := by
  let T := S.filter (fun a => q∈leftWordBall a (C*r))
  have hball : ∀a∈T,a∈leftWordBall q (C*r) := by
    intro a ha
    exact (leftWordBall_mem_comm q a).mp (Finset.mem_filter.mp ha).2
  have hsepT : WordSeparated r T := by
    intro a ha b hb hab
    exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  have hp := word_separated_packing_card_left q T hball hsepT
  have hrad : C*r+r=(C+1)*r := by ring
  rw [hrad] at hp
  have hratio := wordBallCard_hfive_integer_factor (D:=C+1) (R:=r) (by omega) hr
  have hmul : T.card*wordBallCard 2 r≤chargeOverlapConstant C*wordBallCard 2 r :=
    hp.trans hratio
  exact Nat.le_of_mul_le_mul_right hmul (wordBallCard_pos 2 r)

theorem high_band_level_bounds {M k j : ℕ} (hM : 1≤M) (L : ℕ)
    (hj : j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L) :
    j≤k+macroLogWidth M ∧ k<j+L := by
  have hh := Finset.mem_filter.mp hj
  have hjlog : j≤Nat.log2 (2*M*2^k) :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hh.1)
  have hn : 2*M*2^k≠0 := by
    have hMp : 0<M := lt_of_lt_of_le Nat.zero_lt_one hM
    positivity
  have hpj : 2^j≤2*M*2^k := (Nat.le_log2 hn).mp hjlog
  have hwidth : 2*M<2^(macroLogWidth M) := by
    rw [macroLogWidth,Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1<2) (2*M)
  have hupperPow : 2^j<2^(k+macroLogWidth M) := by
    calc
      _≤2*M*2^k := hpj
      _<2^(macroLogWidth M)*2^k :=
        Nat.mul_lt_mul_of_pos_right hwidth (by positivity)
      _=_ := by rw [pow_add];ring
  have hupper : j<k+macroLogWidth M :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ)<2)).mp hupperPow
  have hlow : (2 : ℝ)^k/(2 : ℝ)^L<(2 : ℝ)^j := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh.2
  have hlowerPow : (2 : ℝ)^k<(2 : ℝ)^(j+L) := by
    have h := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ)<2) L)).mp hlow
    simpa only [pow_add] using h
  exact ⟨hupper.le,
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ)<2)).mp hlowerPow⟩

theorem highLevels_card_le (K : Finset ℕ) {M : ℕ} (hM : 1≤M) (L j : ℕ) :
    (highLevels K M L j).card≤L+macroLogWidth M := by
  have hsub : highLevels K M L j⊆
      Finset.Ico (j-macroLogWidth M) (j+L) := by
    intro k hk
    have hb := high_band_level_bounds hM L (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨by omega,hb.2⟩
  calc
    _≤(Finset.Ico (j-macroLogWidth M) (j+L)).card := Finset.card_le_card hsub
    _=(j+L)-(j-macroLogWidth M) := by simp
    _≤L+macroLogWidth M := by omega

def anchoredEndpointRegion (a : Point 2) (H M r : ℕ) (g : Point 2) : Finset (Point 2) :=
  orbitEndpointRegion (leftWordBall a (14*(H+4)*r)) g (symmetricTagWindow M r)

theorem anchoredEndpointRegion_subset {H M r d : ℕ} (a g : Point 2)
    (hword : g∈wordBall 2 d) :
    anchoredEndpointRegion a H M r g⊆leftWordBall a ((14*(H+4)+M*d)*r) := by
  have h := orbitEndpointRegion_subset_leftWordBall
    (leftWordBall a (14*(H+4)*r)) g a (symmetricTagWindow M r)
    (by intro p hp;exact hp) hword
    (M:=M*r) (by
      intro n hn
      have hh := Finset.mem_Ico.mp hn
      have ha : |n|≤((M*r : ℕ) : ℤ) := abs_le.mpr ⟨hh.1,hh.2.le⟩
      have hc : ((n.natAbs : ℕ) : ℤ)≤((M*r : ℕ) : ℤ) := by
        simpa only [Int.natCast_natAbs] using ha
      exact_mod_cast hc)
  have he : 14*(H+4)*r+(M*r)*d=(14*(H+4)+M*d)*r := by ring
  simpa only [anchoredEndpointRegion,he] using h

def topRunTags (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    (a : Point 2) (H M r L : ℕ) : Finset (Point 2) :=
  (sourceOrbitRunTags A g hg).filter (fun q =>
    sourceRunScale A g hg q∈dyadicHighBand (macroscopicScaleSet M r) r L ∧
      q∈anchoredEndpointRegion a H M r g)

theorem mem_topRunTags (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    (a q : Point 2) (H M r L : ℕ) :
    q∈topRunTags A g hg a H M r L ↔
      q∈sourceOrbitRunTags A g hg ∧
        sourceRunScale A g hg q∈dyadicHighBand (macroscopicScaleSet M r) r L ∧
          q∈anchoredEndpointRegion a H M r g := by
  simp only [topRunTags,Finset.mem_filter]

theorem topRunTags_card (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    (a : Point 2) (H M r L : ℕ) :
    (∑j∈dyadicHighBand (macroscopicScaleSet M r) r L,
      localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j)=
        (topRunTags A g hg a H M r L).card := by
  let J := dyadicHighBand (macroscopicScaleSet M r) r L
  let T := anchoredEndpointRegion a H M r g
  have hd : (J : Set ℕ).PairwiseDisjoint (localSourceRunTags A g hg T) := by
    intro i _hi j _hj hij
    exact localSourceRunTags_disjoint A g hg T hij
  have hu : J.biUnion (localSourceRunTags A g hg T)=topRunTags A g hg a H M r L := by
    ext q
    constructor
    · intro hq
      obtain ⟨j,hj,hqj⟩ := Finset.mem_biUnion.mp hq
      have hh := Finset.mem_filter.mp hqj
      have hJ : sourceRunScale A g hg q∈J := by rw [hh.2.1];exact hj
      exact (mem_topRunTags A g hg a q H M r L).mpr ⟨hh.1,hJ,hh.2.2⟩
    · intro hq
      have hh := (mem_topRunTags A g hg a q H M r L).mp hq
      exact Finset.mem_biUnion.mpr
        ⟨sourceRunScale A g hg q,hh.2.1,Finset.mem_filter.mpr ⟨hh.1,rfl,hh.2.2⟩⟩
  calc
    _=(J.biUnion (localSourceRunTags A g hg T)).card := (Finset.card_biUnion hd).symm
    _=_ := congrArg Finset.card hu

theorem topRunTags_fixed_scale_overlap (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L r : ℕ} (hword : g∈wordBall 2 d)
    (hr : 1≤r) (S : Finset (Point 2)) (hsep : WordSeparated r S) (q : Point 2) :
    (S.filter (fun a => q∈topRunTags A g hg a H M r L)).card≤
      chargeOverlapConstant (14*(H+4)+M*d) := by
  have hsub :
      S.filter (fun a => q∈topRunTags A g hg a H M r L)⊆
        S.filter (fun a => q∈leftWordBall a ((14*(H+4)+M*d)*r)) := by
    intro a ha
    have hh := Finset.mem_filter.mp ha
    have hq := (mem_topRunTags A g hg a q H M r L).mp hh.2
    exact Finset.mem_filter.mpr
      ⟨hh.1,anchoredEndpointRegion_subset a g hword hq.2.2⟩
  exact (Finset.card_le_card hsub).trans
    (separated_ball_overlap_card (14*(H+4)+M*d) hr S hsep q)

theorem topRunTags_parent_subset (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L R rho k : ℕ} (hword : g∈wordBall 2 d)
    (parent a : Point 2) (ha : a∈leftWordBall parent R) (hk : 2^k≤rho) :
    topRunTags A g hg a H M (2^k) L⊆
      (orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho) := by
  intro q hq
  have hh := (mem_topRunTags A g hg a q H M (2^k) L).mp hq
  have hcross : q∈orbitCrossings A g := (Finset.mem_filter.mp hh.1).1
  have hlocal := anchoredEndpointRegion_subset a g hword hh.2.2
  have hparent :=
    leftWordBall_subset_of_center_mem (T:=(14*(H+4)+M*d)*2^k) ha hlocal
  have hrad : R+(14*(H+4)+M*d)*2^k≤R+(14*(H+4)+M*d)*rho :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) R
  have houter : q∈leftWordBall parent (R+(14*(H+4)+M*d)*rho) :=
    (mem_leftWordBall parent q).mpr
      (wordBall_mono hrad ((mem_leftWordBall parent q).mp hparent))
  exact Finset.mem_inter.mpr ⟨hcross,houter⟩

theorem finite_incidence_card {X I : Type*} [DecidableEq X] [DecidableEq I]
    (T : Finset X) (S : Finset I) (B : I→Finset X)
    (hsub : ∀i∈S,B i⊆T) :
    (∑i∈S,(B i).card)=∑q∈T,(S.filter (fun i => q∈B i)).card := by
  have hfilter (i : I) (hi : i∈S) : T.filter (fun q => q∈B i)=B i := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hq => ⟨hsub i hi hq,hq⟩⟩
  calc
    _=∑i∈S,∑q∈T,if q∈B i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter,hfilter i hi]
      simp
    _=∑q∈T,∑i∈S,if q∈B i then (1 : ℕ) else 0 := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro q _hq
      rw [←Finset.sum_filter]
      simp

theorem topRunTags_multiscale_overlap (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L : ℕ} (hM : 1≤M) (hword : g∈wordBall 2 d)
    (K : Finset ℕ) (S : ℕ→Finset (Point 2))
    (hsep : ∀k∈K,WordSeparated (2^k) (S k)) (q : Point 2) :
    (∑k∈K,((S k).filter
      (fun a => q∈topRunTags A g hg a H M (2^k) L)).card)≤
        (L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) := by
  let j := sourceRunScale A g hg q
  let P := chargeOverlapConstant (14*(H+4)+M*d)
  have hcount (k : ℕ) (hk : k∈K) :
      ((S k).filter (fun a => q∈topRunTags A g hg a H M (2^k) L)).card≤
        if j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L then P else 0 := by
    by_cases hj : j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L
    · rw [if_pos hj]
      exact topRunTags_fixed_scale_overlap A g hg hword
        (by
          have hp : 0<(2 : ℕ)^k := by positivity
          omega) (S k) (hsep k hk) q
    · rw [if_neg hj]
      have hempty :
          (S k).filter (fun a => q∈topRunTags A g hg a H M (2^k) L)=∅ := by
        apply Finset.ext
        intro a
        constructor
        · intro ha
          have hh := (mem_topRunTags A g hg a q H M (2^k) L).mp
            (Finset.mem_filter.mp ha).2
          exact False.elim (hj hh.2.1)
        · intro ha
          exact False.elim (Finset.notMem_empty a ha)
      simp only [hempty,Finset.card_empty,le_refl]
  calc
    _≤∑k∈K,if j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L then P else 0 :=
      Finset.sum_le_sum hcount
    _=(highLevels K M L j).card*P := by
      rw [←Finset.sum_filter]
      simp only [highLevels,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    _≤_ := Nat.mul_le_mul_right P (highLevels_card_le K hM L j)

theorem topRunTags_carleson (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L R rho : ℕ} (hM : 1≤M)
    (hword : g∈wordBall 2 d) (parent : Point 2) (K : Finset ℕ)
    (S : ℕ→Finset (Point 2))
    (hsep : ∀k∈K,WordSeparated (2^k) (S k))
    (hparent : ∀k∈K,∀a∈S k,a∈leftWordBall parent R)
    (hradii : ∀k∈K,2^k≤rho) :
    (∑k∈K,∑a∈S k,(topRunTags A g hg a H M (2^k) L).card)≤
      ((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d))*
        ((orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho)).card := by
  let T := (orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho)
  let P := (L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d)
  have hsub (k : ℕ) (hk : k∈K) (a : Point 2) (ha : a∈S k) :
      topRunTags A g hg a H M (2^k) L⊆T :=
    topRunTags_parent_subset A g hg hword parent a (hparent k hk a ha) (hradii k hk)
  have hinc (k : ℕ) (hk : k∈K) :
      (∑a∈S k,(topRunTags A g hg a H M (2^k) L).card)=
        ∑q∈T,((S k).filter (fun a => q∈topRunTags A g hg a H M (2^k) L)).card :=
    finite_incidence_card T (S k) (fun a => topRunTags A g hg a H M (2^k) L)
      (hsub k hk)
  calc
    _=∑k∈K,∑q∈T,((S k).filter
        (fun a => q∈topRunTags A g hg a H M (2^k) L)).card :=
      Finset.sum_congr rfl hinc
    _=∑q∈T,∑k∈K,((S k).filter
        (fun a => q∈topRunTags A g hg a H M (2^k) L)).card := Finset.sum_comm
    _≤∑_q∈T,P := Finset.sum_le_sum (fun q _hq =>
      topRunTags_multiscale_overlap A g hg hM hword K S hsep q)
    _=_ := by
      dsimp only [P,T]
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      ring

/-- Actual charges, not a proxy incidence count; the equality with counted
global run tags has been proved above. -/
theorem actual_macroscopic_charge_carleson (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L R rho : ℕ} (hM : 1≤M)
    (hword : g∈wordBall 2 d) (parent : Point 2) (K : Finset ℕ)
    (S : ℕ→Finset (Point 2))
    (hsep : ∀k∈K,WordSeparated (2^k) (S k))
    (hparent : ∀k∈K,∀a∈S k,a∈leftWordBall parent R)
    (hradii : ∀k∈K,2^k≤rho) :
    (∑k∈K,∑a∈S k,
      ∑j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L,
        localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j)≤
      ((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d))*
        ((orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho)).card := by
  simpa only [topRunTags_card] using
    topRunTags_carleson A g hg hM hword parent K S hsep hparent hradii

def badMacroscopicCenters (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    (H M L : ℕ) (eta : ℝ) (k : ℕ) (S : Finset (Point 2)) : Finset (Point 2) :=
  S.filter (fun a => eta*(((2^k : ℕ) : ℝ)^5)≤
    ((topRunTags A g hg a H M (2^k) L).card : ℝ))

theorem bad_macroscopic_centers_weighted (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L R rho : ℕ} (hM : 1≤M)
    (hword : g∈wordBall 2 d) (parent : Point 2) (K : Finset ℕ)
    (S : ℕ→Finset (Point 2))
    (hsep : ∀k∈K,WordSeparated (2^k) (S k))
    (hparent : ∀k∈K,∀a∈S k,a∈leftWordBall parent R)
    (hradii : ∀k∈K,2^k≤rho) (eta : ℝ) :
    eta*(∑k∈K,((badMacroscopicCenters A g hg H M L eta k (S k)).card : ℝ)*
      (((2^k : ℕ) : ℝ)^5))≤
      (((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
        (((orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho)).card : ℝ) := by
  have hnat := topRunTags_carleson (H:=H) (L:=L) A g hg hM hword parent K S hsep hparent hradii
  have hreal :
      (∑k∈K,∑a∈S k,((topRunTags A g hg a H M (2^k) L).card : ℝ))≤
        (((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
          (((orbitCrossings A g)∩leftWordBall parent
            (R+(14*(H+4)+M*d)*rho)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    _=∑k∈K,∑_a∈badMacroscopicCenters A g hg H M L eta k (S k),
        eta*(((2^k : ℕ) : ℝ)^5) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      ring
    _≤∑k∈K,∑a∈badMacroscopicCenters A g hg H M L eta k (S k),
        ((topRunTags A g hg a H M (2^k) L).card : ℝ) := by
      apply Finset.sum_le_sum
      intro k _hk
      apply Finset.sum_le_sum
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    _≤∑k∈K,∑a∈S k,((topRunTags A g hg a H M (2^k) L).card : ℝ) := by
      apply Finset.sum_le_sum
      intro k _hk
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ha _hnot => Nat.cast_nonneg _)
    _≤_ := hreal

theorem bad_macroscopic_centers_packing (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d H M L R rho : ℕ} (hM : 1≤M)
    (hword : g∈wordBall 2 d) (parent : Point 2) (K : Finset ℕ)
    (S : ℕ→Finset (Point 2))
    (hsep : ∀k∈K,WordSeparated (2^k) (S k))
    (hparent : ∀k∈K,∀a∈S k,a∈leftWordBall parent R)
    (hradii : ∀k∈K,2^k≤rho) {eta : ℝ} (heta : 0<eta) :
    (∑k∈K,((badMacroscopicCenters A g hg H M L eta k (S k)).card : ℝ)*
      (((2^k : ℕ) : ℝ)^5))≤
      ((((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
        (((orbitCrossings A g)∩leftWordBall parent
          (R+(14*(H+4)+M*d)*rho)).card : ℝ))/eta := by
  apply (le_div_iff₀ heta).mpr
  calc
    _=eta*(∑k∈K,((badMacroscopicCenters A g hg H M L eta k (S k)).card : ℝ)*
        (((2^k : ℕ) : ℝ)^5)) := mul_comm _ _
    _≤_ := bad_macroscopic_centers_weighted A g hg hM hword parent K S hsep hparent hradii eta

/-- The actual universal-center regularity clause controls the OUTER crossing
count. Its positive-scale condition and outer-plus-word-cost horizon are explicit. -/
theorem regular_bad_macroscopic_centers_weighted
    {A : Finset (Point 2)} {B N d H M L R rho : ℕ}
    (hreg : SourceRegularThrough A B N) (hM : 1≤M)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (parent : Point 2) (K : Finset ℕ) (S : ℕ→Finset (Point 2))
    (hsep : ∀k∈K,WordSeparated (2^k) (S k))
    (hparent : ∀k∈K,∀a∈S k,a∈leftWordBall parent R)
    (hradii : ∀k∈K,2^k≤rho)
    (hpos : 1≤R+(14*(H+4)+M*d)*rho+d)
    (hN : R+(14*(H+4)+M*d)*rho+d≤N) (eta : ℝ) :
    eta*(∑k∈K,((badMacroscopicCenters A g hg H M L eta k (S k)).card : ℝ)*
      (((2^k : ℕ) : ℝ)^5))≤
      (((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
        (d : ℝ)*(B : ℝ)^5*
          (((R+(14*(H+4)+M*d)*rho+d : ℕ) : ℝ)^5) := by
  have hcross := local_orbit_crossings_energy_le A parent
    (R+(14*(H+4)+M*d)*rho) hword
  have hregE := hreg.2.2.1 parent (R+(14*(H+4)+M*d)*rho+d) hpos hN
  have hbound :
      (((orbitCrossings A g)∩leftWordBall parent
        (R+(14*(H+4)+M*d)*rho)).card : ℝ)≤
          (d : ℝ)*((B : ℝ)^5*
            (((R+(14*(H+4)+M*d)*rho+d : ℕ) : ℝ)^5)) :=
    hcross.trans (mul_le_mul_of_nonneg_left hregE (Nat.cast_nonneg d))
  calc
    _≤(((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
        (((orbitCrossings A g)∩leftWordBall parent
          (R+(14*(H+4)+M*d)*rho)).card : ℝ) :=
      bad_macroscopic_centers_weighted A g hg hM hword parent K S hsep hparent hradii eta
    _≤(((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
        ((d : ℝ)*((B : ℝ)^5*
          (((R+(14*(H+4)+M*d)*rho+d : ℕ) : ℝ)^5))) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _=_ := by ring

def actualBoundaryStarts (A : Finset (Point 2)) (parent : Point 2) (R : ℕ) :
    Finset (Point 2) :=
  (A∩leftWordBall parent R).filter (fun a => ∃s : Letter 2,a*s.value∉A)

def boundaryNet (A : Finset (Point 2)) (parent : Point 2) (R k : ℕ) :
    Finset (Point 2) :=
  Classical.choose (exists_word_separated_net (actualBoundaryStarts A parent R) (2^k))

theorem boundaryNet_spec (A : Finset (Point 2)) (parent : Point 2) (R k : ℕ) :
    (∀a∈boundaryNet A parent R k,
      a∈A ∧ a∈leftWordBall parent R ∧ ∃s : Letter 2,a*s.value∉A) ∧
      WordSeparated (2^k) (boundaryNet A parent R k) ∧
        ∀x∈actualBoundaryStarts A parent R,
          ∃a∈boundaryNet A parent R k,a⁻¹*x∈wordBall 2 (2*2^k) := by
  have h := Classical.choose_spec
    (exists_word_separated_net (actualBoundaryStarts A parent R) (2^k))
  refine ⟨?_,h.2.1,h.2.2⟩
  intro a ha
  have hh := Finset.mem_filter.mp (h.1 ha)
  have hab := Finset.mem_inter.mp hh.1
  exact ⟨hab.1,hab.2,hh.2⟩

/-- A genuine family of separated ACTUAL boundary-start nets is instantiated,
rather than assuming the desired multiplicity or an abstract boundary model. -/
theorem actual_boundary_net_charge_carleson
    (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    {d H M L R rho : ℕ} (hM : 1≤M) (hword : g∈wordBall 2 d)
    (parent : Point 2) (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho) :
    (∑k∈K,∑a∈boundaryNet A parent R k,
      ∑j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L,
        localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j)≤
      ((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d))*
        ((orbitCrossings A g)∩leftWordBall parent (R+(14*(H+4)+M*d)*rho)).card := by
  apply actual_macroscopic_charge_carleson A g hg hM hword parent K
    (fun k => boundaryNet A parent R k)
  · intro k _hk
    exact (boundaryNet_spec A parent R k).2.1
  · intro k _hk a ha
    exact ((boundaryNet_spec A parent R k).1 a ha).2.1
  · exact hradii

theorem actual_boundary_bad_centers_packing
    (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    {d H M L R rho : ℕ} (hM : 1≤M) (hword : g∈wordBall 2 d)
    (parent : Point 2) (K : Finset ℕ) (hradii : ∀k∈K,2^k≤rho)
    {eta : ℝ} (heta : 0<eta) :
    (∑k∈K,((badMacroscopicCenters A g hg H M L eta k
      (boundaryNet A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5))≤
      ((((L+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ)*
        (((orbitCrossings A g)∩leftWordBall parent
          (R+(14*(H+4)+M*d)*rho)).card : ℝ))/eta := by
  apply bad_macroscopic_centers_packing A g hg hM hword parent K
    (fun k => boundaryNet A parent R k)
  · intro k _hk
    exact (boundaryNet_spec A parent R k).2.1
  · intro k _hk a ha
    exact ((boundaryNet_spec A parent R k).1 a ha).2.1
  · exact hradii
  · exact heta

/-- Outside the DEFINED large-charge set, every individual actual top-band
charge is small. This does not assert that a center outside that set exists. -/
theorem not_bad_center_top_charge_lt (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M L : ℕ) (eta : ℝ) (k : ℕ)
    (S : Finset (Point 2)) (a : Point 2) (ha : a∈S)
    (hgood : a∉badMacroscopicCenters A g hg H M L eta k S)
    (j : ℕ) (hj : j∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L) :
    (localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j : ℝ)<
      eta*(((2^k : ℕ) : ℝ)^5) := by
  have htotal :
      ((topRunTags A g hg a H M (2^k) L).card : ℝ)<
        eta*(((2^k : ℕ) : ℝ)^5) := by
    apply lt_of_not_ge
    intro hlarge
    exact hgood (Finset.mem_filter.mpr ⟨ha,hlarge⟩)
  have hsingle :
      localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j≤
        ∑i∈dyadicHighBand (macroscopicScaleSet M (2^k)) (2^k) L,
          localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) i :=
    Finset.single_le_sum (fun i _hi => Nat.zero_le _) hj
  rw [topRunTags_card] at hsingle
  have hsingleR :
      (localSourceRunCharge A g hg (anchoredEndpointRegion a H M (2^k) g) j : ℝ)≤
        ((topRunTags A g hg a H M (2^k) L).card : ℝ) := by
    exact_mod_cast hsingle
  exact hsingleR.trans_lt htotal

end
end RicciVerification.L1MacroscopicChargePacking

#print axioms RicciVerification.L1MacroscopicChargePacking.chargeOverlapConstant
#print axioms RicciVerification.L1MacroscopicChargePacking.macroLogWidth
#print axioms RicciVerification.L1MacroscopicChargePacking.highLevels
#print axioms RicciVerification.L1MacroscopicChargePacking.separated_ball_overlap_card
#print axioms RicciVerification.L1MacroscopicChargePacking.high_band_level_bounds
#print axioms RicciVerification.L1MacroscopicChargePacking.highLevels_card_le
#print axioms RicciVerification.L1MacroscopicChargePacking.anchoredEndpointRegion
#print axioms RicciVerification.L1MacroscopicChargePacking.anchoredEndpointRegion_subset
#print axioms RicciVerification.L1MacroscopicChargePacking.topRunTags
#print axioms RicciVerification.L1MacroscopicChargePacking.mem_topRunTags
#print axioms RicciVerification.L1MacroscopicChargePacking.topRunTags_card
#print axioms RicciVerification.L1MacroscopicChargePacking.topRunTags_fixed_scale_overlap
#print axioms RicciVerification.L1MacroscopicChargePacking.topRunTags_parent_subset
#print axioms RicciVerification.L1MacroscopicChargePacking.finite_incidence_card
#print axioms RicciVerification.L1MacroscopicChargePacking.topRunTags_multiscale_overlap
#print axioms RicciVerification.L1MacroscopicChargePacking.topRunTags_carleson
#print axioms RicciVerification.L1MacroscopicChargePacking.actual_macroscopic_charge_carleson
#print axioms RicciVerification.L1MacroscopicChargePacking.badMacroscopicCenters
#print axioms RicciVerification.L1MacroscopicChargePacking.bad_macroscopic_centers_weighted
#print axioms RicciVerification.L1MacroscopicChargePacking.bad_macroscopic_centers_packing
#print axioms RicciVerification.L1MacroscopicChargePacking.regular_bad_macroscopic_centers_weighted
#print axioms RicciVerification.L1MacroscopicChargePacking.actualBoundaryStarts
#print axioms RicciVerification.L1MacroscopicChargePacking.boundaryNet
#print axioms RicciVerification.L1MacroscopicChargePacking.boundaryNet_spec
#print axioms RicciVerification.L1MacroscopicChargePacking.actual_boundary_net_charge_carleson
#print axioms RicciVerification.L1MacroscopicChargePacking.actual_boundary_bad_centers_packing
#print axioms RicciVerification.L1MacroscopicChargePacking.not_bad_center_top_charge_lt