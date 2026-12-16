module

public import RicciVerification.L1CountableGoodScale
public import RicciVerification.L1LocalDirectionEnergy
public import RicciVerification.L1MacroscopicChargeBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual fixed-window anchored weighted charges tend to zero.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI author drafted
the upstream run-charge, packing, good-scale and prefix schedule suppliers
and participated in NY planning. The author is excluded from independent
complete-body reviews of this implementation and ran no Lean, SSH, native
checks, native logs or Comparator.

Every A_n remains the ORIGINAL GLOBAL finite cut. Only the finite endpoint
region is enlarged; neither A_n nor its run-scale function is truncated.
Actual orbit endpoint images, symmetric integer tag windows, actual
localSourceRunTags filters and logarithmic scale sets are compared by
inclusion. Both low/high thresholds use EXACTLY L_n=n. A fixed H and M
eventually fit within n+1, and every fixed projected direction of finite
actual word cost eventually lies in the actual prefix direction family.

The total endpoint bound uses the owned any-anchor word-energy budget
and the UNIVERSAL-CENTER SourceRegularThrough upper clause. Its coefficient
is d*B^5*(14*(H+4)+M*d+d)^5 for the FIXED cost d of the fixed direction;
the growing prefix cost n+1 is not substituted for d. The needed horizon
C*r_n<=N_n follows from the already derived prefix schedule capacity.

The actual low/high-band theorem is instantiated, giving the eventual
upper bound E_fixed/2^n+4*M*eta_n for W_n/r_n^6. Geometric decay and the
proved eta_n->0 then derive the actual anchored weighted-charge limit.
Vanishing is not an assumption. The final existence wrapper chooses ONE
actual prefix schedule before every fixed g,H,M, and proves the limit
for all such fixed parameters. M>=1 is retained; H=0 is allowed.

Anchors are the actual chosen a_n. Exact left-cut translation to origin,
origin-centered compactness/defect applications, preservation of a bad
vertical profile, corona/classification and the NY endpoint remain
separate. No missing translation identity or qualitative conclusion is
silently assumed. Owned any-anchor energy and endpoint suppliers retain
their original primary/AI provenance. Canonical finite-set images and
filters, logarithm/power order, nonnegative sums, squeeze limits and
geometric-series limits retain the pinned Lean/Mathlib original Apache2
attribution, including Mario Carneiro, Jeremy Avigad, Johannes Hoelzl,
Floris van Doorn, Yury Kudryashov, Robert Y. Lewis and Yael Dillies. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option Elab.async false

open Filter
open scoped Topology BigOperators
namespace RicciVerification.L1AnchoredChargeLimit
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1SampledBadTriplesAverage
open RicciVerification.L1MacroscopicChargeBands
open RicciVerification.L1MacroscopicChargePacking
open RicciVerification.L1CountableGoodScale
attribute [local instance] Classical.propDecidable

theorem orbitEndpointRegion_mono {m : ℕ} (P Q : Finset (Point m))
    (g : Point m) (I J : Finset ℤ) (hP : P⊆Q) (hI : I⊆J) :
    orbitEndpointRegion P g I⊆orbitEndpointRegion Q g J := by
  intro q hq
  obtain ⟨p,hp,t,ht,he⟩ := (mem_orbitEndpointRegion P g I q).mp hq
  exact (mem_orbitEndpointRegion Q g J q).mpr ⟨p,hP hp,t,hI ht,he⟩

theorem symmetricTagWindow_mono {M M' : ℕ} (hM : M≤M') (r : ℕ) :
    symmetricTagWindow M r⊆symmetricTagWindow M' r := by
  intro t ht
  have hh := Finset.mem_Ico.mp ht
  have hbound : ((M*r : ℕ) : ℤ)≤((M'*r : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right r hM
  exact Finset.mem_Ico.mpr
    ⟨by linarith only [hh.1,hbound],by linarith only [hh.2,hbound]⟩

theorem anchoredEndpointRegion_mono (a g : Point 2) {H H' M M' : ℕ}
    (hH : H≤H') (hM : M≤M') (r : ℕ) :
    anchoredEndpointRegion a H M r g⊆anchoredEndpointRegion a H' M' r g := by
  apply orbitEndpointRegion_mono
  · intro p hp
    apply (mem_leftWordBall a p).mpr
    exact wordBall_mono
      (Nat.mul_le_mul_right r
        (Nat.mul_le_mul_left 14 (Nat.add_le_add hH le_rfl)))
      ((mem_leftWordBall a p).mp hp)
  · exact symmetricTagWindow_mono hM r

theorem localSourceRunCharge_mono_region {m : ℕ} (A : Finset (Point m))
    (g : Point m) (hg : g.x≠0 ∨ g.y≠0) (T U : Finset (Point m))
    (hTU : T⊆U) (j : ℕ) :
    localSourceRunCharge A g hg T j≤localSourceRunCharge A g hg U j := by
  unfold localSourceRunCharge
  apply Finset.card_le_card
  intro p hp
  have hh := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hh.1,hh.2.1,hTU hh.2.2⟩

theorem macroscopicScaleSet_mono {M M' r : ℕ}
    (hM : 1≤M) (hr : 1≤r) (hMM : M≤M') :
    macroscopicScaleSet M r⊆macroscopicScaleSet M' r := by
  have hM' : 1≤M' := hM.trans hMM
  have hz : 2*M*r≠0 := by
    have hMp : 0<M := by omega
    have hrp : 0<r := by omega
    positivity
  have hz' : 2*M'*r≠0 := by
    have hMp : 0<M' := by omega
    have hrp : 0<r := by omega
    positivity
  intro j hj
  have hjlog : j≤Nat.log2 (2*M*r) :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hp : 2^j≤2*M*r := (Nat.le_log2 hz).mp hjlog
  have hprod : 2*M*r≤2*M'*r :=
    Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hMM)
  exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
    ((Nat.le_log2 hz').mpr (hp.trans hprod)))

theorem dyadicHighBand_mono_window {M M' r : ℕ}
    (hM : 1≤M) (hr : 1≤r) (hMM : M≤M') (L : ℕ) :
    dyadicHighBand (macroscopicScaleSet M r) r L⊆
      dyadicHighBand (macroscopicScaleSet M' r) r L := by
  intro j hj
  have hh := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨macroscopicScaleSet_mono hM hr hMM hh.1,hh.2⟩

def anchoredCharge (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (a : Point 2) (H M r j : ℕ) : ℝ :=
  (localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j : ℝ)

def anchoredWeightedCharge (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (a : Point 2) (H M r : ℕ) : ℝ :=
  ∑j∈macroscopicScaleSet M r,(2 : ℝ)^j*anchoredCharge A g hg a H M r j

theorem anchoredWeightedCharge_at_one (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) :
    anchoredWeightedCharge A g hg (1 : Point 2) H M r=
      macroscopicWeightedCharge A g hg H M r := rfl

/-- A short adaptation of the owned any-anchor word-energy budget.
The coefficient uses FIXED d,H,M, independently of any prefix schedule. -/
theorem regular_anchored_charge_total
    {A : Finset (Point 2)} {B N H M r d : ℕ}
    (hreg : SourceRegularThrough A B N) (hr : 1≤r)
    (a g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (hword : g∈wordBall 2 d)
    (hN : (14*(H+4)+M*d+d)*r≤N) (J : Finset ℕ) :
    (∑j∈J,anchoredCharge A g hg a H M r j)≤
      (d : ℝ)*(B : ℝ)^5*((14*(H+4)+M*d+d : ℕ) : ℝ)^5*(r : ℝ)^5 := by
  let R : ℕ := (14*(H+4)+M*d)*r
  let C : ℕ := 14*(H+4)+M*d+d
  have hT : anchoredEndpointRegion a H M r g⊆leftWordBall a R :=
    anchoredEndpointRegion_subset a g hword
  have hmono :
      (∑j∈J,anchoredCharge A g hg a H M r j)≤
        ∑j∈J,(localSourceRunCharge A g hg (leftWordBall a R) j : ℝ) := by
    apply Finset.sum_le_sum
    intro j _hj
    change (localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j : ℝ)≤_
    exact_mod_cast localSourceRunCharge_mono_region A g hg
      (anchoredEndpointRegion a H M r g) (leftWordBall a R) hT j
  have hwordE :
      (∑j∈J,(localSourceRunCharge A g hg (leftWordBall a R) j : ℝ))≤
        (d : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+d) := by
    simpa only [Nat.cast_sum] using
      local_source_run_word_energy_budget A a g hg hword R J
  have hdr : d≤d*r := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hr
  have hRadius : R+d≤C*r := by
    calc
      _≤R+d*r := Nat.add_le_add le_rfl hdr
      _=_ := by dsimp only [R,C];ring
  have hpos : 1≤R+d := by
    have hrp : 0<r := by omega
    have hRp : 0<R := by dsimp only [R];positivity
    omega
  have hupper := hreg.2.2.1 a (R+d) hpos (hRadius.trans hN)
  have hpow : ((R+d : ℕ) : ℝ)^5≤((C*r : ℕ) : ℝ)^5 := by
    exact_mod_cast Nat.pow_le_pow_left hRadius 5
  calc
    _≤(d : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+d) := hmono.trans hwordE
    _≤(d : ℝ)*((B : ℝ)^5*((R+d : ℕ) : ℝ)^5) :=
      mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg d)
    _≤(d : ℝ)*((B : ℝ)^5*((C*r : ℕ) : ℝ)^5) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg d)
    _=_ := by dsimp only [C];norm_num only [Nat.cast_mul];ring

/-- Actual prefix-smallness is transferred to FIXED H,M regions and their
exact high filters, retaining L_n=n and the original GLOBAL A_n. -/
theorem eventual_fixed_top_bound (B : ℕ)
    (A : ℕ→Finset (Point 2)) (parent a : ℕ→Point 2) (k : ℕ→ℕ)
    (hgood : ∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n))
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (d : ℕ) (hword : g∈wordBall 2 d)
    (H M : ℕ) (hM : 1≤M) :
    ∀ᶠ n : ℕ in atTop,
      ∀j∈dyadicHighBand (macroscopicScaleSet M (2^(k n))) (2^(k n)) n,
        anchoredCharge (A n) g hg (a n) H M (2^(k n)) j<
          prefixEta n*(((2^(k n) : ℕ) : ℝ)^5) := by
  filter_upwards [eventually_mem_prefixDirections g hg d hword,
    eventually_ge_atTop H,eventually_ge_atTop M] with n hgn hnH hnM
  have hr : 1≤(2 : ℕ)^(k n) := by
    have hp : 0<(2 : ℕ)^(k n) := by positivity
    omega
  rcases hgood n with ⟨_hmin,_hmax,_hnet,_hcut,_hball,_hcross,hind,_htotal⟩
  intro j hj
  have hjPrefix := dyadicHighBand_mono_window hM hr
    (by omega : M≤n+1) n hj
  have hprefix := hind g hgn j hjPrefix
  have hregion := anchoredEndpointRegion_mono (a n) g
    (by omega : H≤n+1) (by omega : M≤n+1) (2^(k n))
  have hcharge : anchoredCharge (A n) g hg (a n) H M (2^(k n)) j≤
      (localSourceRunCharge (A n) g hg
        (anchoredEndpointRegion (a n) (n+1) (n+1) (2^(k n)) g) j : ℝ) := by
    change (localSourceRunCharge (A n) g hg
      (anchoredEndpointRegion (a n) H M (2^(k n)) g) j : ℝ)≤_
    exact_mod_cast localSourceRunCharge_mono_region (A n) g hg
      (anchoredEndpointRegion (a n) H M (2^(k n)) g)
      (anchoredEndpointRegion (a n) (n+1) (n+1) (2^(k n)) g) hregion j
  exact hcharge.trans_lt hprefix

/-- The actual anchored weighted limit is DERIVED from selected prefix scales,
fixed-cost endpoint control and the proved low/high-band estimate. -/
theorem anchored_weighted_charge_tendsto_zero (B : ℕ)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ)
    (parent a : ℕ→Point 2) (k : ℕ→ℕ)
    (hgood : ∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n))
    (hreg : ∀n,SourceRegularThrough (A n) B (N n))
    (hN : ∀n,prefixHorizon B n≤N n)
    (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (d : ℕ) (hword : g∈wordBall 2 d)
    (H M : ℕ) (hM : 1≤M) :
    Tendsto (fun n => anchoredWeightedCharge (A n) g hg (a n) H M (2^(k n))/
      (((2^(k n) : ℕ) : ℝ)^6)) atTop (𝓝 0) := by
  let E : ℝ := (d : ℝ)*(B : ℝ)^5*((14*(H+4)+M*d+d : ℕ) : ℝ)^5
  have htop := eventual_fixed_top_bound B A parent a k hgood g hg d hword H M hM
  have hcap := schedule_eventual_capacity B A N parent a k hgood hN
    (14*(H+4)+M*d+d)
  have hbound : ∀ᶠ n : ℕ in atTop,
      anchoredWeightedCharge (A n) g hg (a n) H M (2^(k n))/
        (((2^(k n) : ℕ) : ℝ)^6)≤E/(2 : ℝ)^n+4*(M : ℝ)*prefixEta n := by
    filter_upwards [htop,hcap] with n hnTop hnCap
    have hr : 1≤(2 : ℕ)^(k n) := by
      have hp : 0<(2 : ℕ)^(k n) := by positivity
      omega
    apply macroscopic_charge_band_bound hM hr n
      (anchoredCharge (A n) g hg (a n) H M (2^(k n)))
      E (prefixEta n) (by dsimp only [E];positivity) (prefixEta_pos n).le
    · intro j _hj
      exact Nat.cast_nonneg _
    · exact regular_anchored_charge_total (hreg n) hr (a n) g hg hword hnCap
        (macroscopicScaleSet M (2^(k n)))
    · intro j hj hhigh
      exact (hnTop j (Finset.mem_filter.mpr ⟨hj,hhigh⟩)).le
  have hlo : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ)≤anchoredWeightedCharge (A n) g hg (a n) H M (2^(k n))/
        (((2^(k n) : ℕ) : ℝ)^6) := by
    exact Filter.Eventually.of_forall (fun n =>
      div_nonneg (Finset.sum_nonneg (fun j _hj =>
        mul_nonneg (pow_nonneg (by norm_num) j) (Nat.cast_nonneg _)))
        (pow_nonneg (Nat.cast_nonneg _) 6))
  have hgeom : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hfirst : Tendsto (fun n : ℕ => E/(2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div,div_eq_mul_inv,inv_pow,mul_zero,one_mul] using
      (tendsto_const_nhds (x:=E)).mul hgeom
  have hsecond :
      Tendsto (fun n : ℕ => 4*(M : ℝ)*prefixEta n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x:=4*(M : ℝ))).mul prefixEta_tendsto_zero
  exact squeeze_zero' hlo hbound (by simpa only [zero_add] using hfirst.add hsecond)

/-- ONE actual sequence is chosen before EVERY fixed projected direction,
finite word cost and fixed H,M. Vanishing is a conclusion, never an input. -/
theorem exists_schedule_with_all_anchored_charge_limits
    (B : ℕ) (hB : 1≤B)
    (A : ℕ→Finset (Point 2)) (N : ℕ→ℕ)
    (parent : ℕ→Point 2) (s : ℕ→Letter 2)
    (hreg : ∀n,SourceRegularThrough (A n) B (N n))
    (hN : ∀n,prefixHorizon B n≤N n)
    (ha : ∀n,parent n∈A n) (has : ∀n,parent n*(s n).value∉A n) :
    ∃(k : ℕ→ℕ) (a : ℕ→Point 2),
      (∀n,PrefixGoodAt B n (A n) (parent n) (k n) (a n)) ∧
        Tendsto (fun n => (2 : ℕ)^(k n)) atTop atTop ∧
          (∀L : ℕ,∀ᶠ n : ℕ in atTop,L*2^(k n)≤N n) ∧
            ∀(g : Point 2) (hg : g.x≠0 ∨ g.y≠0) (d : ℕ),
              g∈wordBall 2 d → ∀H M : ℕ,1≤M →
                Tendsto (fun n =>
                  anchoredWeightedCharge (A n) g hg (a n) H M (2^(k n))/
                    (((2^(k n) : ℕ) : ℝ)^6)) atTop (𝓝 0) := by
  obtain ⟨k,a,hgood,hescape,hcapacity⟩ :=
    exists_countable_good_schedule_with_capacity B hB A N parent s hreg hN ha has
  refine ⟨k,a,hgood,hescape,hcapacity,?_⟩
  intro g hg d hword H M hM
  exact anchored_weighted_charge_tendsto_zero B A N parent a k hgood hreg hN
    g hg d hword H M hM

end
end RicciVerification.L1AnchoredChargeLimit

#print axioms RicciVerification.L1AnchoredChargeLimit.orbitEndpointRegion_mono
#print axioms RicciVerification.L1AnchoredChargeLimit.symmetricTagWindow_mono
#print axioms RicciVerification.L1AnchoredChargeLimit.anchoredEndpointRegion_mono
#print axioms RicciVerification.L1AnchoredChargeLimit.localSourceRunCharge_mono_region
#print axioms RicciVerification.L1AnchoredChargeLimit.macroscopicScaleSet_mono
#print axioms RicciVerification.L1AnchoredChargeLimit.dyadicHighBand_mono_window
#print axioms RicciVerification.L1AnchoredChargeLimit.anchoredCharge
#print axioms RicciVerification.L1AnchoredChargeLimit.anchoredWeightedCharge
#print axioms RicciVerification.L1AnchoredChargeLimit.anchoredWeightedCharge_at_one
#print axioms RicciVerification.L1AnchoredChargeLimit.regular_anchored_charge_total
#print axioms RicciVerification.L1AnchoredChargeLimit.eventual_fixed_top_bound
#print axioms RicciVerification.L1AnchoredChargeLimit.anchored_weighted_charge_tendsto_zero
#print axioms RicciVerification.L1AnchoredChargeLimit.exists_schedule_with_all_anchored_charge_limits
