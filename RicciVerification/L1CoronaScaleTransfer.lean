module

public import RicciVerification.L1CriticalProfileCover
public import RicciVerification.L1WhitneyErrorTail
public import RicciVerification.L1CoarseScaleChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Conditional transfer from a macro word-ball profile to the original box.

Author: source_inventory Codex AI, exclusively authorized for this new leaf
and excluded from independent review of these bodies. Prior source geometry,
coherent-cell/phase/selected-pivot work and shared NY/CK planning are disclosed.
Root retains the actual finite critical-box cover and inverse-square tail
proofs; Math retains the natural floor-scale suppliers. Canonical natural
division/minimal witnesses, ordered powers, finite sums and norm APIs retain
their pinned Lean/Mathlib original contributors and Apache 2.0 notices.
No canonical implementation is copied or modified.

MacroWordProfileBound is an EXPLICIT conditional interface. It keeps the
actual SourceRegularThrough cut and horizon N, the cutoff/lag/top-radius
guards, the source word ball and the finite truncation. This leaf does not
assert that an arbitrary cut satisfies that macro bound.

Set M=4P+1, S0=max(cutoff,16^lag), threshold=M*S0 BEFORE choosing A,a,r.
At r>=threshold the ACTUAL floor s=r/M satisfies s>=S0 and r<=2M*s.
The least hierarchy radius at least 2s is below 32s, hence fits the macro
word radius 56s, with lag<=T+1. Its capacity P*56s<=14r uses M>=4P.
The original regularity horizon stays EXACTLY 14r. The literal box(2s)
lies in its word ball of radius28s, so the macro bound at radius56s gives
the coefficient (max L 0)*28^5 when normalized by (2s)^5. Root's actual
cover/tail theorem then pays box(2r), without changing nets or test bases.

Below the fixed threshold, every finite profile on U is at most 2*card(U),
from the checked radius-one inverse-square tail. The actual box cardinality
therefore gives 31104*r^6<=31104*threshold*r^5. The maximum of the two
constants is fixed before all cuts/centers/radii and is nonnegative.
Empty finite domains, K=0, P=0 and zero cutoff/lag cause no division by zero:
the chosen M and threshold are positive. No CC-distance identity, assumed
box/word-ball equality, macro theorem, corona or full NY claim is made.
Focused checks, if authorized, concern this changed leaf with cached imports
only and are separately receipted; no full audit or Comparator is asserted.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1CoronaScaleTransfer
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells
open L1CriticalProfileCover L1WhitneyErrorTail
attribute [local instance] Classical.propDecidable

def MacroWordProfileBound (C P cutoff lag : ℕ) (L : ℝ) : Prop :=
  ∀(A : Finset (Point 2))(N : ℕ)(a : Point 2)(R T K : ℕ),
    SourceRegularThrough A C N → 1≤R → cutoff≤R → lag≤T+1 →
      innerRadius T≤R → P*R≤N → K≤(innerRadius T)^2 →
        ‖localCutVerticalVector A (leftWordBall a R) K‖≤L*(R : ℝ)^5

def scaleDivisor (P : ℕ) : ℕ := 4*P+1

def baseThreshold (cutoff lag : ℕ) : ℕ := max cutoff (16^lag)

def scaleThreshold (P cutoff lag : ℕ) : ℕ :=
  scaleDivisor P*baseThreshold cutoff lag

theorem scaleDivisor_pos (P : ℕ) : 1≤scaleDivisor P := by
  unfold scaleDivisor
  omega

theorem baseThreshold_pos (cutoff lag : ℕ) : 1≤baseThreshold cutoff lag := by
  have hp : 0<(16 : ℕ)^lag := pow_pos (by norm_num) lag
  exact (by omega : 1≤16^lag).trans (le_max_right cutoff (16^lag))

theorem shrunk_scale_data {P cutoff lag r : ℕ}
    (hr : scaleThreshold P cutoff lag≤r) :
    let M := scaleDivisor P
    let s := r/M
    1≤s ∧ s≤r ∧ r≤(2*M)*s ∧ cutoff≤s ∧ 16^lag≤s ∧ M*s≤r := by
  let M := scaleDivisor P
  let S0 := baseThreshold cutoff lag
  have hM : 1≤M := scaleDivisor_pos P
  have hS0 : 1≤S0 := baseThreshold_pos cutoff lag
  have hMr : M≤r := by
    have hm : M≤M*S0 := by simpa only [mul_one] using Nat.mul_le_mul_left M hS0
    exact hm.trans hr
  obtain ⟨hs,hsr,hcap⟩ := shrunk_radius_spec hM hMr
  have hmin : S0≤r/M := (Nat.le_div_iff_mul_le (by omega : 0<M)).mpr
    (by simpa only [scaleThreshold,Nat.mul_comm] using hr)
  have hcut : cutoff≤S0 := le_max_left _ _
  have hlag : 16^lag≤S0 := le_max_right _ _
  have hprod : M*(r/M)≤r := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self r M
  exact ⟨hs,hsr,hcap,hcut.trans hmin,hlag.trans hmin,hprod⟩

/-- The actual least 16-power is selected, with an explicit small upper bound. -/
theorem exists_macro_level {s lag : ℕ} (hs : 1≤s) (hslag : 16^lag≤s) :
    ∃T : ℕ,lag≤T+1 ∧ 2*s≤ innerRadius T ∧ innerRadius T<32*s := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*s) (by norm_num : (1 : ℕ)<16)
  have hex : ∃T : ℕ,2*s≤(16 : ℕ)^T := ⟨n,hn.le⟩
  let T := Nat.find hex
  have hlo : 2*s≤(16 : ℕ)^T := Nat.find_spec hex
  have hT : T≠0 := by
    intro hz
    rw [hz,pow_zero] at hlo
    omega
  have hprev : (16 : ℕ)^(T-1)<2*s :=
    lt_of_not_ge (Nat.find_min hex (by omega : T-1<T))
  have hupper : (16 : ℕ)^T<32*s := by
    calc
      _=16^(T-1)*16 := by rw [←pow_succ,show T-1+1=T by omega]
      _<(2*s)*16 := Nat.mul_lt_mul_of_pos_right hprev (by norm_num)
      _=32*s := by ring
  have hpow : (16 : ℕ)^lag≤16^T := hslag.trans ((by omega : s≤2*s).trans hlo)
  have hlagT : lag≤T := (Nat.pow_le_pow_iff_right (by norm_num : (1 : ℕ)<16)).mp hpow
  exact ⟨T,by omega,hlo,hupper⟩

theorem local_profile_region_mono (A U V : Finset (Point 2))
    (hUV : U⊆V) (K : ℕ) :
    ‖localCutVerticalVector A U K‖≤‖localCutVerticalVector A V K‖ := by
  have h := local_vector_cover A U ({()} : Finset Unit) (fun _ => V)
    (by intro x hx;exact ⟨(),by simp,hUV hx⟩) K
  simpa only [Finset.sum_singleton] using h

/-- This is a true all-K finite-domain estimate, including empty U and K=0. -/
theorem local_profile_le_twice_card (A U : Finset (Point 2)) (K : ℕ) :
    ‖localCutVerticalVector A U K‖≤2*(U.card : ℝ) := by
  have hdom : ‖localCutVerticalVector A U K‖≤‖tailVector (U.card : ℝ) 0 K‖ := by
    apply finite_ltwo_norm_mono _ _ (localCutVerticalVector_nonneg A U K)
    intro k
    have hk : 0<k.val+1 := by omega
    have h := div_le_div_of_nonneg_right
      (rightLocalCutPerimeter_le_card A U (central 2 ((k.val+1 : ℕ) : ℤ)))
      (Nat.cast_nonneg (k.val+1))
    simpa only [localCutVerticalVector,tailVector,PiLp.toLp_apply,hk,ite_true] using h
  have ht := tailVector_radius_bound (U.card : ℝ) (Nat.cast_nonneg _) (r:=1) (by omega) K
  have ht' : ‖tailVector (U.card : ℝ) 0 K‖≤2*(U.card : ℝ) := by
    simpa only [one_pow,Nat.sub_self,Nat.cast_one,div_one] using ht
  exact hdom.trans ht'

theorem local_profile_box_coarse (A : Finset (Point 2)) (a : Point 2)
    {r : ℕ} (hr : 1≤r) (K : ℕ) :
    ‖localCutVerticalVector A (a • integerBox 2 (2*r)) K‖≤31104*(r : ℝ)^6 := by
  have hc : ((a • integerBox 2 (2*r)).card : ℝ)≤243*(((2*r : ℕ) : ℝ)^6) := by
    have h := (integerBox_card_growth (show 1≤2*r by omega)).2
    have hcast : ((integerBox 2 (2*r)).card : ℝ)≤((243*(2*r)^6 : ℕ) : ℝ) := by
      exact_mod_cast h
    simpa only [Finset.card_smul_finset,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hcast
  apply (local_profile_le_twice_card A _ K).trans
  have h := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ)≤2)
  exact h.trans_eq (by push_cast;ring)

theorem double_box_subset_macro_ball (a : Point 2) {s : ℕ} (hs : 1≤s) :
    a • integerBox 2 (2*s)⊆leftWordBall a (56*s) := by
  intro x hx
  have h := (source_integer_box_geometry a (show 1≤2*s by omega)).2.1 hx
  exact (mem_leftWordBall a x).mpr
    (wordBall_mono (by omega : 14*(2*s)≤56*s) ((mem_leftWordBall a x).mp h))

def largeProfileConstant (P : ℕ) (L : ℝ) : ℝ :=
  32*(profileCoverConstant (2*scaleDivisor P) : ℝ)*((max L 0)*(28 : ℝ)^5+486)

def smallProfileConstant (P cutoff lag : ℕ) : ℝ :=
  31104*(scaleThreshold P cutoff lag : ℝ)

def transferConstant (P cutoff lag : ℕ) (L : ℝ) : ℝ :=
  max (largeProfileConstant P L) (smallProfileConstant P cutoff lag)

theorem transferConstant_nonneg (P cutoff lag : ℕ) (L : ℝ) :
    0≤transferConstant P cutoff lag L := by
  have hL : 0≤max L 0 := le_max_right _ _
  have hlarge : 0≤largeProfileConstant P L := by
    unfold largeProfileConstant
    positivity
  exact hlarge.trans (le_max_left _ _)

/-- Only the macro interface is conditional. All scale and capacity guards
at the original horizon 14r are derived here. -/
theorem large_radius_profile_bound {C P cutoff lag : ℕ} {L : ℝ}
    (hmacro : MacroWordProfileBound C P cutoff lag L)
    (A : Finset (Point 2)) (a : Point 2) {r : ℕ}
    (hr : 1≤r) (hlarge : scaleThreshold P cutoff lag≤r)
    (hreg : SourceRegularThrough A C (14*r)) (K : ℕ) :
    ‖localCutVerticalVector A (a • integerBox 2 (2*r)) K‖≤
      largeProfileConstant P L*(r : ℝ)^5 := by
  let M := scaleDivisor P
  let s := r/M
  obtain ⟨hs,hsr,hcap,hcut,hslag,hprod⟩ := shrunk_scale_data hlarge
  change 1≤s at hs
  change s≤r at hsr
  change r≤(2*M)*s at hcap
  change cutoff≤s at hcut
  change 16^lag≤s at hslag
  change M*s≤r at hprod
  obtain ⟨T,hlag,hlo,hupper⟩ := exists_macro_level hs hslag
  change lag≤T+1 at hlag
  change 2*s≤ innerRadius T at hlo
  change innerRadius T<32*s at hupper
  have hR : 1≤56*s := by nlinarith only [hs]
  have hcutR : cutoff≤56*s := by omega
  have htop : innerRadius T≤56*s := by omega
  have hcapacity : P*(56*s)≤14*r := by
    have hPM : 4*P≤M := by unfold M scaleDivisor;omega
    have hmuls := Nat.mul_le_mul_right s hPM
    nlinarith only [hmuls,hprod]
  have hL : 0≤max L 0 := le_max_right _ _
  have hlocal (b : Point 2) :
      ‖localCutVerticalVector A (b • integerBox 2 (2*s)) ((2*s)^2)‖≤
        ((max L 0)*(28 : ℝ)^5)*(((2*s : ℕ) : ℝ)^5) := by
    have hm := hmacro A (14*r) b (56*s) T ((2*s)^2) hreg hR hcutR hlag htop
      hcapacity (Nat.pow_le_pow_left hlo 2)
    have hm' : ‖localCutVerticalVector A (leftWordBall b (56*s)) ((2*s)^2)‖≤
        (max L 0)*(((56*s : ℕ) : ℝ)^5) :=
      hm.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (by positivity))
    exact ((local_profile_region_mono A _ _ (double_box_subset_macro_ball b hs) _).trans hm').trans_eq
      (by push_cast;ring)
  have h := critical_profile_of_local_boxes A a hr hs hsr hcap
    ((max L 0)*(28 : ℝ)^5) (by positivity) hlocal K
  exact h

theorem small_radius_profile_bound (P cutoff lag : ℕ)
    (A : Finset (Point 2)) (a : Point 2) {r : ℕ}
    (hr : 1≤r) (hsmall : r<scaleThreshold P cutoff lag) (K : ℕ) :
    ‖localCutVerticalVector A (a • integerBox 2 (2*r)) K‖≤
      smallProfileConstant P cutoff lag*(r : ℝ)^5 := by
  have hrbound : (r : ℝ)≤(scaleThreshold P cutoff lag : ℝ) := by exact_mod_cast hsmall.le
  have hpow : 0≤(r : ℝ)^5 := by positivity
  calc
    _≤31104*(r : ℝ)^6 := local_profile_box_coarse A a hr K
    _=31104*(r : ℝ)*(r : ℝ)^5 := by ring
    _≤31104*(scaleThreshold P cutoff lag : ℝ)*(r : ℝ)^5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrbound (by norm_num)) hpow
    _=_ := rfl

theorem macro_to_critical_box_bound {C P cutoff lag : ℕ} {L : ℝ}
    (hmacro : MacroWordProfileBound C P cutoff lag L)
    (A : Finset (Point 2)) (a : Point 2) {r : ℕ}
    (hr : 1≤r) (hreg : SourceRegularThrough A C (14*r)) :
    ‖localCutVerticalVector A (a • integerBox 2 (2*r)) (r^2)‖≤
      transferConstant P cutoff lag L*(r : ℝ)^5 := by
  by_cases hlarge : scaleThreshold P cutoff lag≤r
  · exact (large_radius_profile_bound hmacro A a hr hlarge hreg (r^2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (small_radius_profile_bound P cutoff lag A a hr (lt_of_not_ge hlarge) (r^2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The requested original critical-box endpoint, conditional only on the
actual macro profile interface, with one nonnegative constant before ALL cuts. -/
theorem macro_to_critical_box_endpoint {C P cutoff lag : ℕ} {L : ℝ}
    (hmacro : MacroWordProfileBound C P cutoff lag L) :
    ∃L' : ℝ,0≤L' ∧
      ∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),1≤r →
        SourceRegularThrough A C (14*r) →
          ‖localCutVerticalVector A (a • integerBox 2 (2*r)) (r^2)‖≤L'*(r : ℝ)^5 := by
  exact ⟨transferConstant P cutoff lag L,transferConstant_nonneg P cutoff lag L,
    fun A a r hr hreg => macro_to_critical_box_bound hmacro A a hr hreg⟩

end
end RicciVerification.L1CoronaScaleTransfer
end

#print axioms RicciVerification.L1CoronaScaleTransfer.MacroWordProfileBound
#print axioms RicciVerification.L1CoronaScaleTransfer.scaleDivisor
#print axioms RicciVerification.L1CoronaScaleTransfer.baseThreshold
#print axioms RicciVerification.L1CoronaScaleTransfer.scaleThreshold
#print axioms RicciVerification.L1CoronaScaleTransfer.scaleDivisor_pos
#print axioms RicciVerification.L1CoronaScaleTransfer.baseThreshold_pos
#print axioms RicciVerification.L1CoronaScaleTransfer.shrunk_scale_data
#print axioms RicciVerification.L1CoronaScaleTransfer.exists_macro_level
#print axioms RicciVerification.L1CoronaScaleTransfer.local_profile_region_mono
#print axioms RicciVerification.L1CoronaScaleTransfer.local_profile_le_twice_card
#print axioms RicciVerification.L1CoronaScaleTransfer.local_profile_box_coarse
#print axioms RicciVerification.L1CoronaScaleTransfer.double_box_subset_macro_ball
#print axioms RicciVerification.L1CoronaScaleTransfer.largeProfileConstant
#print axioms RicciVerification.L1CoronaScaleTransfer.smallProfileConstant
#print axioms RicciVerification.L1CoronaScaleTransfer.transferConstant
#print axioms RicciVerification.L1CoronaScaleTransfer.transferConstant_nonneg
#print axioms RicciVerification.L1CoronaScaleTransfer.large_radius_profile_bound
#print axioms RicciVerification.L1CoronaScaleTransfer.small_radius_profile_bound
#print axioms RicciVerification.L1CoronaScaleTransfer.macro_to_critical_box_bound
#print axioms RicciVerification.L1CoronaScaleTransfer.macro_to_critical_box_endpoint
