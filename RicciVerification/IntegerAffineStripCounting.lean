module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Kernel arithmetic for finite integer affine strips.

Primary Codex AI implementation, excluded from independent review of these
bodies. These exact finite bounds are supporting ingredients for replacing
nearly vertical symmetric affine cuts by actual vertical cuts. No Heisenberg
metric/plane equivalence, corona, regularity or NY endpoint is asserted here.

For EVERY finite signed integer set satisfying |a*z+b|<=delta, a nonzero
REAL a and delta>=0, its actual cardinality is <=2*delta/|a|+1. The proof
uses the actual minimum and maximum, integer interval cardinality, and the
two endpoint inequalities. Empty sets and either sign of a are retained.
The finite-family version pays each slice and makes no disjointness premise.
All numerical inequalities use kernel ring/order/cast proofs.

Canonical min/max, integer interval cardinality, finite union/image counts,
real absolute value and ordered-field tactics retain the pinned Mathlib
Apache 2.0 notices and original contributors, including Mario Carneiro,
Jeremy Avigad, Robert Y. Lewis, Yael Dillies and the original contributors.
No copied proof body is represented as original work.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.IntegerAffineStripCounting
noncomputable section
attribute [local instance] Classical.propDecidable

theorem integer_affine_strip_card_le (S : Finset ℤ) (a b delta : ℝ)
    (ha : a≠0) (hdelta : 0≤delta)
    (hstrip : ∀z∈S,|a*(z : ℝ)+b|≤delta) :
    (S.card : ℝ)≤2*delta/|a|+1 := by
  by_cases hS : S.Nonempty
  · let lo : ℤ := S.min' hS
    let hi : ℤ := S.max' hS
    have hlo : lo∈S := S.min'_mem hS
    have hhi : hi∈S := S.max'_mem hS
    have horder : lo≤hi := S.min'_le_max' hS
    have hsub : S⊆Finset.Icc lo hi := by
      intro z hz
      exact Finset.mem_Icc.mpr ⟨S.min'_le z hz,S.le_max' z hz⟩
    have hcardZ : (S.card : ℤ)≤hi+1-lo := by
      have hc : (S.card : ℤ)≤((Finset.Icc lo hi).card : ℤ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [Int.card_Icc_of_le lo hi (by omega : lo≤hi+1)] at hc
      exact hc
    have hcard : (S.card : ℝ)≤(hi : ℝ)-(lo : ℝ)+1 := by
      have hcR : (S.card : ℝ)≤(hi : ℝ)+1-(lo : ℝ) := by exact_mod_cast hcardZ
      linarith only [hcR]
    have hd : 0≤(hi : ℝ)-(lo : ℝ) := by exact_mod_cast sub_nonneg.mpr horder
    have htri := abs_sub_le (a*(hi : ℝ)+b) (0 : ℝ) (a*(lo : ℝ)+b)
    simp only [sub_zero,zero_sub,abs_neg] at htri
    have he : (a*(hi : ℝ)+b)-(a*(lo : ℝ)+b)=a*((hi : ℝ)-(lo : ℝ)) := by ring
    rw [he,abs_mul,abs_of_nonneg hd] at htri
    have hlen : |a| *((hi : ℝ)-(lo : ℝ))≤2*delta :=
      htri.trans (by linarith only [hstrip hi hhi,hstrip lo hlo])
    have hwidth : (hi : ℝ)-(lo : ℝ)≤2*delta/|a| := by
      apply (le_div_iff₀ (abs_pos.mpr ha)).mpr
      nlinarith only [hlen]
    linarith only [hcard,hwidth]
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he,Finset.card_empty,Nat.cast_zero]
    have hp : 0≤2*delta/|a| := div_nonneg (by positivity) (abs_nonneg a)
    linarith only [hp]

theorem integer_affine_strip_filter_card_le (Z : Finset ℤ) (a b delta : ℝ)
    (ha : a≠0) (hdelta : 0≤delta) :
    ((Z.filter (fun z : ℤ => |a*(z : ℝ)+b|≤delta)).card : ℝ)≤2*delta/|a|+1 :=
  integer_affine_strip_card_le _ a b delta ha hdelta
    (fun _z hz => (Finset.mem_filter.mp hz).2)

/-- Actual finite product slices. Each pair retains its original label. -/
def affineStripPairs {I : Type*} [DecidableEq I]
    (P : Finset I) (Z : Finset ℤ) (a : ℝ) (b : I→ℝ) (delta : ℝ) :
    Finset (I×ℤ) :=
  P.attach.biUnion (fun p =>
    (Z.filter (fun z : ℤ => |a*(z : ℝ)+b p.1|≤delta)).image (fun z => (p.1,z)))

theorem mem_affineStripPairs {I : Type*} [DecidableEq I]
    (P : Finset I) (Z : Finset ℤ) (a : ℝ) (b : I→ℝ) (delta : ℝ) (i : I) (z : ℤ) :
    (i,z)∈affineStripPairs P Z a b delta ↔
      i∈P ∧ z∈Z ∧ |a*(z : ℝ)+b i|≤delta := by
  constructor
  · intro h
    obtain ⟨p,_hp,hpair⟩ := Finset.mem_biUnion.mp h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hpair
    have hi : p.1=i := congrArg Prod.fst he
    have hz : w=z := congrArg Prod.snd he
    subst i
    subst z
    exact ⟨p.2,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
  · rintro ⟨hi,hz,hband⟩
    exact Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_attach P ⟨i,hi⟩,
      Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hband⟩,rfl⟩⟩

theorem affineStripPairs_card_le {I : Type*} [DecidableEq I]
    (P : Finset I) (Z : Finset ℤ) (a : ℝ) (b : I→ℝ) (delta : ℝ)
    (ha : a≠0) (hdelta : 0≤delta) :
    ((affineStripPairs P Z a b delta).card : ℝ)≤
      (P.card : ℝ)*(2*delta/|a|+1) := by
  have hnat : (affineStripPairs P Z a b delta).card≤
      ∑p∈P.attach,(Z.filter (fun z : ℤ => |a*(z : ℝ)+b p.1|≤delta)).card := by
    apply (Finset.card_biUnion_le).trans
    exact Finset.sum_le_sum (fun _p _hp => Finset.card_image_le)
  have hreal : ((affineStripPairs P Z a b delta).card : ℝ)≤
      ∑p∈P.attach,((Z.filter (fun z : ℤ => |a*(z : ℝ)+b p.1|≤delta)).card : ℝ) := by
    have hc : ((affineStripPairs P Z a b delta).card : ℝ)≤
        ((∑p∈P.attach,(Z.filter (fun z : ℤ => |a*(z : ℝ)+b p.1|≤delta)).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_sum] using hc
  calc
    _≤∑p∈P.attach,((Z.filter (fun z : ℤ => |a*(z : ℝ)+b p.1|≤delta)).card : ℝ) := hreal
    _≤∑_p∈P.attach,(2*delta/|a|+1) := Finset.sum_le_sum
      (fun p _hp => integer_affine_strip_filter_card_le Z a (b p.1) delta ha hdelta)
    _=_ := by simp only [Finset.sum_const,Finset.card_attach,nsmul_eq_mul]

end
end RicciVerification.IntegerAffineStripCounting
end

#print axioms RicciVerification.IntegerAffineStripCounting.integer_affine_strip_card_le
#print axioms RicciVerification.IntegerAffineStripCounting.integer_affine_strip_filter_card_le
#print axioms RicciVerification.IntegerAffineStripCounting.affineStripPairs
#print axioms RicciVerification.IntegerAffineStripCounting.mem_affineStripPairs
#print axioms RicciVerification.IntegerAffineStripCounting.affineStripPairs_card_le
