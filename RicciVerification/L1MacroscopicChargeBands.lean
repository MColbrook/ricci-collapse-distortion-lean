module

public import RicciVerification.L1SampledBadTriplesAverage
public import RicciVerification.L1LocalDirectionEnergy
public import RicciVerification.L1CutRegularScales
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Finite dyadic endpoint bands with an actual H5 total endpoint supplier.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author
participated in source-run, finite-direction, continuum-sampling and NY
band-splitting planning. The author is excluded from independent
complete-body reviews of this implementation and ran no Lean, SSH,
native checks, logs or Comparator.

The scalar estimate keeps TOP-BAND SMALLNESS as an EXPLICIT HYPOTHESIS.
For nonnegative charges on J=range(log2(2*M*r)+1), M,r>=1,
a total endpoint budget E*r^5 and the macroscopic assumptions
r/2^L < 2^j -> c_j <= eta*r^5 give
(sum_j 2^j*c_j)/r^6 <= E/2^L+4*M*eta.
The low and high filters are complementary on the ENTIRE finite J.
The geometric sum and every normalization inequality are proved below.

The actual H5 specialization uses ONE FIXED source direction g with a
word of length at most d, retaining every actual crossing anchor in the
finite orbit endpoint region. There is no coset/parity representative
selection. The region starts in the actual identity-centered ball of
radius 14*(H+4)*r and uses offsets in Ico(-M*r)(M*r). It is contained in
the ball of radius 14*(H+4)*r+(M*r)*d. Enlarging by d and using r>=1
puts the energy scale below C*r, C=14*(H+4)+M*d+d.

The exact SourceRegularThrough upper-energy clause is universal in
the center, so this use requires no boundary-start or membership
hypothesis. The other three regularity clauses are not used here.
The horizon C*r<=N remains explicit. Endpoint disjointness and actual
long-step word energy yield the total endpoint coefficient
d*B^5*C^5 before EVERY finite set J. Nonzero horizontal projection
is required by the owned run supplier. It is never inferred from
regularity. The displayed macroscopic weighted theorem is conditional
on the separate actual top-band hypothesis.

No top-band smallness, vanishing defect, corona, monotonicity,
classification or Naor--Young endpoint is concluded. Charges count
endpoints, not run lengths. This is finite algebra and source endpoint
bookkeeping, not a proof of the paper's non-monotonicity formula.
Owned run, word and regularity suppliers retain their recorded authors'
credit. Canonical natural logarithms and powers, finite sums, ordered
fields, integer intervals and ring normalization retain the pinned
Lean/Mathlib Apache2 original-contributor attribution, including
Mario Carneiro, Jeremy Avigad, Johannes Holzl, Robert Y. Lewis,
Floris van Doorn, Yury Kudryashov and Yael Dillies. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open scoped BigOperators
namespace RicciVerification.L1MacroscopicChargeBands
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1SampledBadTriplesAverage

def macroscopicScaleSet (M r : ℕ) : Finset ℕ :=
  Finset.range (Nat.log2 (2*M*r)+1)

def dyadicLowBand (J : Finset ℕ) (r L : ℕ) : Finset ℕ :=
  J.filter (fun j => (2 : ℝ)^j≤(r : ℝ)/(2 : ℝ)^L)

def dyadicHighBand (J : Finset ℕ) (r L : ℕ) : Finset ℕ :=
  J.filter (fun j => (r : ℝ)/(2 : ℝ)^L<(2 : ℝ)^j)

theorem two_pow_sum_range (n : ℕ) :
    (∑j∈Finset.range n,(2 : ℝ)^j)=(2 : ℝ)^n-1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring

theorem macroscopic_dyadic_weight_sum_le {M r : ℕ}
    (hM : 1≤M) (hr : 1≤r) :
    (∑j∈macroscopicScaleSet M r,(2 : ℝ)^j)≤4*(M : ℝ)*(r : ℝ) := by
  have hn : 2*M*r≠0 := by
    have hMp : 0<M := lt_of_lt_of_le Nat.zero_lt_one hM
    have hrp : 0<r := lt_of_lt_of_le Nat.zero_lt_one hr
    positivity
  have hp : 2^(Nat.log2 (2*M*r))≤2*M*r := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hn
  have hpR : (2 : ℝ)^(Nat.log2 (2*M*r))≤2*(M : ℝ)*(r : ℝ) := by
    exact_mod_cast hp
  rw [macroscopicScaleSet,two_pow_sum_range,pow_succ]
  nlinarith only [hpR]

theorem dyadic_weighted_sum_split (J : Finset ℕ) (r L : ℕ) (c : ℕ→ℝ) :
    (∑j∈J,(2 : ℝ)^j*c j)=
      (∑j∈dyadicLowBand J r L,(2 : ℝ)^j*c j)+
        (∑j∈dyadicHighBand J r L,(2 : ℝ)^j*c j) := by
  classical
  simp only [dyadicLowBand,dyadicHighBand,Finset.sum_filter]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases h : (2 : ℝ)^j≤(r : ℝ)/(2 : ℝ)^L
  · simp only [if_pos h,if_neg (not_lt_of_ge h),add_zero]
  · simp only [if_neg h,if_pos (lt_of_not_ge h),zero_add]

theorem low_band_weighted_sum_le (J : Finset ℕ) (r L : ℕ)
    (c : ℕ→ℝ) (E : ℝ) (hc : ∀j∈J,0≤c j)
    (htotal : (∑j∈J,c j)≤E*(r : ℝ)^5) :
    (∑j∈dyadicLowBand J r L,(2 : ℝ)^j*c j)≤
      ((r : ℝ)/(2 : ℝ)^L)*(E*(r : ℝ)^5) := by
  classical
  have hsum : (∑j∈dyadicLowBand J r L,c j)≤∑j∈J,c j := by
    rw [dyadicLowBand,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with h
    · exact le_rfl
    · exact hc j hj
  calc
    _≤∑j∈dyadicLowBand J r L,((r : ℝ)/(2 : ℝ)^L)*c j := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_filter.mp hj
      exact mul_le_mul_of_nonneg_right hh.2 (hc j hh.1)
    _=((r : ℝ)/(2 : ℝ)^L)*(∑j∈dyadicLowBand J r L,c j) := by
      rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (hsum.trans htotal)
      (div_nonneg (Nat.cast_nonneg r) (pow_nonneg (by norm_num) L))

theorem high_band_weighted_sum_le (J : Finset ℕ) (r L : ℕ)
    (c : ℕ→ℝ) (eta : ℝ) (heta : 0≤eta)
    (htop : ∀j∈J,(r : ℝ)/(2 : ℝ)^L<(2 : ℝ)^j→c j≤eta*(r : ℝ)^5) :
    (∑j∈dyadicHighBand J r L,(2 : ℝ)^j*c j)≤
      (eta*(r : ℝ)^5)*(∑j∈J,(2 : ℝ)^j) := by
  classical
  have hsum : (∑j∈dyadicHighBand J r L,(2 : ℝ)^j)≤
      ∑j∈J,(2 : ℝ)^j := by
    rw [dyadicHighBand,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _hj
    split_ifs with h
    · exact le_rfl
    · exact pow_nonneg (by norm_num) j
  calc
    _≤∑j∈dyadicHighBand J r L,(2 : ℝ)^j*(eta*(r : ℝ)^5) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_filter.mp hj
      exact mul_le_mul_of_nonneg_left (htop j hh.1 hh.2)
        (pow_nonneg (by norm_num) j)
    _=(eta*(r : ℝ)^5)*(∑j∈dyadicHighBand J r L,(2 : ℝ)^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _≤_ := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg heta (pow_nonneg (Nat.cast_nonneg r) 5))

theorem macroscopic_charge_band_bound {M r : ℕ} (hM : 1≤M) (hr : 1≤r)
    (L : ℕ) (c : ℕ→ℝ) (E eta : ℝ) (hE : 0≤E) (heta : 0≤eta)
    (hc : ∀j∈macroscopicScaleSet M r,0≤c j)
    (htotal : (∑j∈macroscopicScaleSet M r,c j)≤E*(r : ℝ)^5)
    (htop : ∀j∈macroscopicScaleSet M r,
      (r : ℝ)/(2 : ℝ)^L<(2 : ℝ)^j→c j≤eta*(r : ℝ)^5) :
    (∑j∈macroscopicScaleSet M r,(2 : ℝ)^j*c j)/(r : ℝ)^6≤
      E/(2 : ℝ)^L+4*(M : ℝ)*eta := by
  have hrp : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hpow : 0<(2 : ℝ)^L := pow_pos (by norm_num) L
  have hlo := low_band_weighted_sum_le (macroscopicScaleSet M r) r L c E hc htotal
  have hhi := high_band_weighted_sum_le (macroscopicScaleSet M r) r L c eta heta htop
  have hgeom := macroscopic_dyadic_weight_sum_le hM hr
  have hhi' :
      (∑j∈dyadicHighBand (macroscopicScaleSet M r) r L,(2 : ℝ)^j*c j)≤
        (eta*(r : ℝ)^5)*(4*(M : ℝ)*(r : ℝ)) :=
    hhi.trans (mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg heta (pow_nonneg (Nat.cast_nonneg r) 5)))
  apply (div_le_iff₀ (pow_pos hrp 6)).mpr
  calc
    _=(∑j∈dyadicLowBand (macroscopicScaleSet M r) r L,(2 : ℝ)^j*c j)+
        (∑j∈dyadicHighBand (macroscopicScaleSet M r) r L,(2 : ℝ)^j*c j) :=
      dyadic_weighted_sum_split (macroscopicScaleSet M r) r L c
    _≤((r : ℝ)/(2 : ℝ)^L)*(E*(r : ℝ)^5)+
        (eta*(r : ℝ)^5)*(4*(M : ℝ)*(r : ℝ)) := add_le_add hlo hhi'
    _=(E/(2 : ℝ)^L+4*(M : ℝ)*eta)*(r : ℝ)^6 := by
      field_simp [ne_of_gt hpow] <;> ring

def macroscopicEndpointRegion (H M r : ℕ) (g : Point 2) : Finset (Point 2) :=
  orbitEndpointRegion (leftWordBall (1 : Point 2) (14*(H+4)*r)) g
    (symmetricTagWindow M r)

def macroscopicCharge (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r j : ℕ) : ℝ :=
  (localSourceRunCharge A g hg (macroscopicEndpointRegion H M r g) j : ℝ)

def macroscopicWeightedCharge (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) : ℝ :=
  ∑j∈macroscopicScaleSet M r,(2 : ℝ)^j*macroscopicCharge A g hg H M r j

theorem macroscopicWeightedCharge_eq_natCast (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) :
    macroscopicWeightedCharge A g hg H M r=
      (((∑j∈Finset.range (Nat.log2 (2*M*r)+1),
        2^j*localSourceRunCharge A g hg
          (orbitEndpointRegion (leftWordBall (1 : Point 2) (14*(H+4)*r)) g
            (symmetricTagWindow M r)) j) : ℕ) : ℝ) := by
  simp only [macroscopicWeightedCharge,macroscopicScaleSet,macroscopicCharge,
    macroscopicEndpointRegion,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem macroscopicEndpointRegion_subset {H M r d : ℕ} (g : Point 2)
    (hword : g∈wordBall 2 d) :
    macroscopicEndpointRegion H M r g⊆
      leftWordBall (1 : Point 2) (14*(H+4)*r+(M*r)*d) := by
  apply orbitEndpointRegion_subset_leftWordBall
    (leftWordBall (1 : Point 2) (14*(H+4)*r)) g (1 : Point 2)
    (symmetricTagWindow M r) (by intro p hp;exact hp) hword
  intro n hn
  have hh := Finset.mem_Ico.mp hn
  have ha : |n|≤((M*r : ℕ) : ℤ) :=
    abs_le.mpr ⟨hh.1,hh.2.le⟩
  have hc : ((n.natAbs : ℕ) : ℤ)≤((M*r : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs] using ha
  exact_mod_cast hc

/-- The actual endpoint estimate holds for every finite scale set J.
Only the universal-center upper-energy clause of hreg is used. -/
theorem regular_macroscopic_charge_total {A : Finset (Point 2)} {B N H M r d : ℕ}
    (hreg : SourceRegularThrough A B N) (hr : 1≤r)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (hN : (14*(H+4)+M*d+d)*r≤N) (J : Finset ℕ) :
    (∑j∈J,macroscopicCharge A g hg H M r j)≤
      (d : ℝ)*(B : ℝ)^5*((14*(H+4)+M*d+d : ℕ) : ℝ)^5*(r : ℝ)^5 := by
  let R : ℕ := 14*(H+4)*r+(M*r)*d
  let C : ℕ := 14*(H+4)+M*d+d
  have hT :
      macroscopicEndpointRegion H M r g⊆leftWordBall (1 : Point 2) R :=
    macroscopicEndpointRegion_subset g hword
  have hinter :
      (orbitCrossings A g)∩macroscopicEndpointRegion H M r g⊆
        (orbitCrossings A g)∩leftWordBall (1 : Point 2) R := by
    intro p hp
    have hh := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr ⟨hh.1,hT hh.2⟩
  have heNat :
      (∑j∈J,localSourceRunCharge A g hg (macroscopicEndpointRegion H M r g) j)≤
        ((orbitCrossings A g)∩leftWordBall (1 : Point 2) R).card :=
    (local_source_run_endpoint_budget A g hg (macroscopicEndpointRegion H M r g) J).trans
      (Finset.card_le_card hinter)
  have he :
      (∑j∈J,macroscopicCharge A g hg H M r j)≤
        (((orbitCrossings A g)∩leftWordBall (1 : Point 2) R).card : ℝ) := by
    simpa only [macroscopicCharge,Nat.cast_sum] using
      (show ((∑j∈J,localSourceRunCharge A g hg
        (macroscopicEndpointRegion H M r g) j : ℕ) : ℝ)≤
          (((orbitCrossings A g)∩leftWordBall (1 : Point 2) R).card : ℝ) by
        exact_mod_cast heNat)
  have hdr : d≤d*r := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hr
  have hRadius : R+d≤C*r := by
    calc
      R+d≤R+d*r := Nat.add_le_add_left hdr R
      _=C*r := by dsimp only [R,C];ring
  have hpos : 1≤R+d := by
    have hrp : 0<r := lt_of_lt_of_le Nat.zero_lt_one hr
    have hbase : 0<14*(H+4)*r := by positivity
    dsimp only [R]
    omega
  have hregE := hreg.2.2.1 (1 : Point 2) (R+d) hpos (hRadius.trans hN)
  have hpow : ((R+d : ℕ) : ℝ)^5≤((C*r : ℕ) : ℝ)^5 := by
    exact_mod_cast Nat.pow_le_pow_left hRadius 5
  calc
    _≤(((orbitCrossings A g)∩leftWordBall (1 : Point 2) R).card : ℝ) := he
    _≤(d : ℝ)*leftHorizontalEnergy (cutIndicator A) (1 : Point 2) (R+d) :=
      local_orbit_crossings_energy_le A (1 : Point 2) R hword
    _≤(d : ℝ)*((B : ℝ)^5*((R+d : ℕ) : ℝ)^5) :=
      mul_le_mul_of_nonneg_left hregE (Nat.cast_nonneg d)
    _≤(d : ℝ)*((B : ℝ)^5*((C*r : ℕ) : ℝ)^5) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg (Nat.cast_nonneg B) 5))
        (Nat.cast_nonneg d)
    _=_ := by dsimp only [C];push_cast;ring

theorem regular_macroscopic_endpoint_total {A : Finset (Point 2)} {B N H M r d : ℕ}
    (hreg : SourceRegularThrough A B N) (hr : 1≤r)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (hN : (14*(H+4)+M*d+d)*r≤N) :
    (∑j∈macroscopicScaleSet M r,macroscopicCharge A g hg H M r j)≤
      (d : ℝ)*(B : ℝ)^5*((14*(H+4)+M*d+d : ℕ) : ℝ)^5*(r : ℝ)^5 :=
  regular_macroscopic_charge_total hreg hr g hg hword hN (macroscopicScaleSet M r)

theorem regular_macroscopic_weighted_charge_bound
    {A : Finset (Point 2)} {B N H M r d : ℕ}
    (hreg : SourceRegularThrough A B N) (hM : 1≤M) (hr : 1≤r)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (hN : (14*(H+4)+M*d+d)*r≤N) (L : ℕ) (eta : ℝ) (heta : 0≤eta)
    (htop : ∀j∈macroscopicScaleSet M r,
      (r : ℝ)/(2 : ℝ)^L<(2 : ℝ)^j→
        macroscopicCharge A g hg H M r j≤eta*(r : ℝ)^5) :
    macroscopicWeightedCharge A g hg H M r/(r : ℝ)^6≤
      ((d : ℝ)*(B : ℝ)^5*((14*(H+4)+M*d+d : ℕ) : ℝ)^5)/(2 : ℝ)^L+
        4*(M : ℝ)*eta := by
  apply macroscopic_charge_band_bound hM hr L (macroscopicCharge A g hg H M r)
    ((d : ℝ)*(B : ℝ)^5*((14*(H+4)+M*d+d : ℕ) : ℝ)^5) eta (by positivity) heta
  · intro j _hj
    exact Nat.cast_nonneg _
  · exact regular_macroscopic_endpoint_total hreg hr g hg hword hN
  · exact htop

end
end RicciVerification.L1MacroscopicChargeBands

#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopicScaleSet
#print axioms RicciVerification.L1MacroscopicChargeBands.dyadicLowBand
#print axioms RicciVerification.L1MacroscopicChargeBands.dyadicHighBand
#print axioms RicciVerification.L1MacroscopicChargeBands.two_pow_sum_range
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopic_dyadic_weight_sum_le
#print axioms RicciVerification.L1MacroscopicChargeBands.dyadic_weighted_sum_split
#print axioms RicciVerification.L1MacroscopicChargeBands.low_band_weighted_sum_le
#print axioms RicciVerification.L1MacroscopicChargeBands.high_band_weighted_sum_le
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopic_charge_band_bound
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopicEndpointRegion
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopicCharge
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopicWeightedCharge
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopicWeightedCharge_eq_natCast
#print axioms RicciVerification.L1MacroscopicChargeBands.macroscopicEndpointRegion_subset
#print axioms RicciVerification.L1MacroscopicChargeBands.regular_macroscopic_charge_total
#print axioms RicciVerification.L1MacroscopicChargeBands.regular_macroscopic_endpoint_total
#print axioms RicciVerification.L1MacroscopicChargeBands.regular_macroscopic_weighted_charge_bound