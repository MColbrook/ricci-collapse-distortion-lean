module

public import RicciVerification.L1ScaleBandBoundaryCover
public import RicciVerification.L1RegularBoxCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual node-band vertical profiles and fifth-power bad-node cost.
Author: primary Codex AI. Actual scale bands, source word-ball counts, finite
cut profiles and inverse-square envelopes are reused with their separately
credited owned provenance. Canonical finite norm sums, casts, powers and kernel
algebra retain pinned Lean/Mathlib Apache 2.0 notices. Numerical constants use
proof-producing arithmetic only.
Each node contributes only its actual16-adic central-shift band. The true
radius-Hr word-ball profile is dominated by a paid inverse-square envelope,
so its norm is at most7776 H^6 r^5 forH>=1, including level zero. Finite sums
of actual bad-node profiles are therefore controlled by the actual fifth-power
node mass. No bad-node Carleson bound or desired corona/NY conclusion is a
premise of the per-node result. Any later total mass estimate must be supplied
by the proved concrete model-failure/stop budgets. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1BandProfileBounds
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1ScaleBandBoundaryCover L1WhitneyErrorTail
attribute [local instance] Classical.propDecidable

def tailRadius (j : ℕ) : ℕ := max 1 (lowerRadius j)

theorem tailRadius_pos (j : ℕ) : 1≤tailRadius j := le_max_left _ _

theorem innerRadius_le_sixteen_tail (j : ℕ) : innerRadius j≤16*tailRadius j := by
  cases j with
  | zero => norm_num [innerRadius_zero,tailRadius,lowerRadius_zero]
  | succ j =>
      rw [tailRadius,lowerRadius_succ,max_eq_right (Nat.succ_le_iff.mpr (innerRadius_pos j)),innerRadius_succ]

theorem tailLower_le_band_lower (j : ℕ) : (tailRadius j)^2-1≤(lowerRadius j)^2 := by
  by_cases hz : lowerRadius j=0
  · simp [tailRadius,hz]
  · have hh : 1≤lowerRadius j := by omega
    rw [tailRadius,max_eq_right hh]
    exact Nat.sub_le _ _

def bandVector (A : Finset (Point 2)) (H : ℕ) (v : CellTag) (K : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => if InBand v.1 (k.val+1) then
    localCutVerticalVector A (leftWordBall v.2 (H*innerRadius v.1)) K k else 0)

theorem bandVector_nonneg (A : Finset (Point 2)) (H : ℕ) (v : CellTag)
    (K : ℕ) (k : Fin K) : 0≤bandVector A H v K k := by
  simp only [bandVector,PiLp.toLp_apply]
  split_ifs
  · exact localCutVerticalVector_nonneg _ _ _ _
  · exact le_rfl

theorem bandVector_envelope (A : Finset (Point 2)) (H : ℕ) (v : CellTag) (K : ℕ) :
    ‖bandVector A H v K‖≤
      ‖tailVector (wordBallCard 2 (H*innerRadius v.1) : ℝ) ((tailRadius v.1)^2-1) K‖ := by
  apply finite_ltwo_norm_mono _ _ (bandVector_nonneg A H v K)
  intro k
  by_cases hk : InBand v.1 (k.val+1)
  · have ht : (tailRadius v.1)^2-1<k.val+1 :=
      (tailLower_le_band_lower v.1).trans_lt hk.1
    simp only [bandVector,tailVector,PiLp.toLp_apply,hk,ht,ite_true,localCutVerticalVector]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc := rightLocalCutPerimeter_le_card A (leftWordBall v.2 (H*innerRadius v.1))
      (central 2 ((k.val+1 : ℕ) : ℤ))
    simpa only [leftWordBall_card] using hc
  · simp only [bandVector,tailVector,PiLp.toLp_apply,hk,ite_false]
    split_ifs <;> positivity

theorem bandVector_radius_five (A : Finset (Point 2)) (H : ℕ) (hH : 1≤H)
    (v : CellTag) (K : ℕ) :
    ‖bandVector A H v K‖≤7776*(H : ℝ)^6*(innerRadius v.1 : ℝ)^5 := by
  let r := innerRadius v.1
  let m := tailRadius v.1
  let C : ℝ := (wordBallCard 2 (H*r) : ℝ)
  have hm : (0 : ℝ)<m := by exact_mod_cast tailRadius_pos v.1
  have hr : 1≤r := Nat.succ_le_iff.mpr (innerRadius_pos v.1)
  have hc : C≤243*(H : ℝ)^6*(r : ℝ)^6 := by
    have h := wordBallCard_upper_power 2 (H*r) (by nlinarith only [hH,hr])
    norm_num only [show 2*2+1=5 by omega,show 2*2+2=6 by omega,
      show (3 : ℕ)^5=243 by norm_num] at h
    have hn : wordBallCard 2 (H*r)≤243*H^6*r^6 := h.trans_eq (by ring)
    change (wordBallCard 2 (H*r) : ℝ)≤_
    exact_mod_cast hn
  have hscale : (r : ℝ)≤16*(m : ℝ) := by exact_mod_cast innerRadius_le_sixteen_tail v.1
  have hprod := mul_le_mul_of_nonneg_left hscale
    (by positivity : 0≤486*(H : ℝ)^6*(r : ℝ)^5)
  have htail := tailVector_radius_bound C (Nat.cast_nonneg _) (tailRadius_pos v.1) K
  have he := bandVector_envelope A H v K
  change ‖bandVector A H v K‖≤‖tailVector C (m^2-1) K‖ at he
  calc
    _≤2*C/(m : ℝ) := he.trans htail
    _≤7776*(H : ℝ)^6*(r : ℝ)^5 := by
      apply (div_le_iff₀ hm).mpr
      nlinarith only [hc,hprod]

theorem bad_nodes_profile_bound (A : Finset (Point 2)) (H : ℕ) (hH : 1≤H)
    (Bad : Finset CellTag) (K : ℕ) :
    ‖∑v∈Bad,bandVector A H v K‖≤
      7776*(H : ℝ)^6*(∑v∈Bad,(innerRadius v.1 : ℝ)^5) := by
  calc
    _≤∑v∈Bad,‖bandVector A H v K‖ := norm_sum_le _ _
    _≤∑v∈Bad,(7776*(H : ℝ)^6*(innerRadius v.1 : ℝ)^5) :=
      Finset.sum_le_sum (fun v _ => bandVector_radius_five A H hH v K)
    _=_ := by rw [Finset.mul_sum]

end
end RicciVerification.L1BandProfileBounds

#print axioms RicciVerification.L1BandProfileBounds.tailRadius
#print axioms RicciVerification.L1BandProfileBounds.tailRadius_pos
#print axioms RicciVerification.L1BandProfileBounds.innerRadius_le_sixteen_tail
#print axioms RicciVerification.L1BandProfileBounds.tailLower_le_band_lower
#print axioms RicciVerification.L1BandProfileBounds.bandVector
#print axioms RicciVerification.L1BandProfileBounds.bandVector_nonneg
#print axioms RicciVerification.L1BandProfileBounds.bandVector_envelope
#print axioms RicciVerification.L1BandProfileBounds.bandVector_radius_five
#print axioms RicciVerification.L1BandProfileBounds.bad_nodes_profile_bound
