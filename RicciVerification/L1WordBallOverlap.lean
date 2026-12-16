module

public import RicciVerification.L1ScaleBandBoundaryCover
public import RicciVerification.L1WordEnergyCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual bounded overlap of enlarged boundary-net word balls.
Author: primary Codex AI. Actual signed word-ball volume/separation and finite
nonnegative sums retain their separately recorded owned authorship. Canonical
finite filters/images, group translations, sum reindexing, casts and kernel
arithmetic retain pinned Lean/Mathlib Apache 2.0 original notices.
For an actual radius-r separated source set, no point belongs to more than
2*32^6*243*(H+1)^6 radius-Hr word balls. This is derived from actual disjoint
radius-r balls and actual sixth-power volume estimates. The corresponding
finite nonnegative-sum inequality counts every multiplicity explicitly.
No overlap or corona estimate is assumed; later graph-profile applications
must supply their genuine common finite containing region. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1WordBallOverlap
noncomputable section
open Lattice L1Perimeter
attribute [local instance] Classical.propDecidable

def overlapConstant (H : ℕ) : ℕ := 2*32^6*243*(H+1)^6

theorem actual_center_packing {S : Finset (Point 2)} {r H : ℕ}
    (hr : 1≤r) (hsep : WordSeparated r S) (x : Point 2)
    (hcenters : ∀p∈S,p∈leftWordBall x (H*r)) : S.card≤overlapConstant H := by
  let U : Finset (Point 2) := S.image (fun p => x⁻¹*p)
  have hcard : U.card=S.card := Finset.card_image_of_injective S (fun p q h => by simpa using h)
  have hU (p : Point 2) (hp : p∈U) : p∈wordBall 2 (H*r) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (mem_leftWordBall x q).mp (hcenters q hq)
  have hsepU : WordSeparated r U := by
    intro p hp q hq hpq
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    have hpq' : p'≠q' := fun h => hpq (congrArg (fun t => x⁻¹*t) h)
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using hsep p' hp' q' hq' hpq'
  have hpack := word_separated_packing_card U hU hsepU
  rw [hcard] at hpack
  have hlo : r^6≤2*32^6*wordBallCard 2 r := by
    simpa using wordBallCard_lower_power (m:=2) (by omega) (by omega) r
  have hup : wordBallCard 2 (H*r+r)≤243*((H+1)*r)^6 := by
    have h := wordBallCard_upper_power 2 (H*r+r) (by omega)
    norm_num only [show 2*2+1=5 by omega,show 2*2+2=6 by omega,
      show (3 : ℕ)^5=243 by norm_num] at h
    simpa only [show H*r+r=(H+1)*r by ring] using h
  have hfinal : S.card*r^6≤overlapConstant H*r^6 := by
    calc
      _≤S.card*(2*32^6*wordBallCard 2 r) := Nat.mul_le_mul_left _ hlo
      _=(2*32^6)*(S.card*wordBallCard 2 r) := by ring
      _≤(2*32^6)*wordBallCard 2 (H*r+r) := Nat.mul_le_mul_left _ hpack
      _≤(2*32^6)*(243*((H+1)*r)^6) := Nat.mul_le_mul_left _ hup
      _=overlapConstant H*r^6 := by unfold overlapConstant;ring
  have hleft : r^6*S.card≤r^6*overlapConstant H := by simpa only [Nat.mul_comm] using hfinal
  exact Nat.le_of_mul_le_mul_left hleft (by positivity)

theorem neighborhood_multiplicity {S : Finset (Point 2)} {r H : ℕ}
    (hr : 1≤r) (hsep : WordSeparated r S) (x : Point 2) :
    (S.filter (fun p => x∈leftWordBall p (H*r))).card≤overlapConstant H := by
  let U := S.filter (fun p => x∈leftWordBall p (H*r))
  have hsepU : WordSeparated r U := by
    intro p hp q hq hpq
    exact hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
  apply actual_center_packing hr hsepU x
  intro p hp
  have h := inv_mem_wordBall ((mem_leftWordBall p x).mp (Finset.mem_filter.mp hp).2)
  exact (mem_leftWordBall x p).mpr (by simpa only [mul_inv_rev,inv_inv] using h)

theorem finite_overlap_sum {S T : Finset (Point 2)} {r H : ℕ}
    (hr : 1≤r) (hsep : WordSeparated r S) (f : Point 2 → ℝ) (hf : ∀x,0≤f x)
    (hcontain : ∀p∈S,leftWordBall p (H*r)⊆T) :
    (∑p∈S,∑x∈leftWordBall p (H*r),f x)≤(overlapConstant H : ℝ)*(∑x∈T,f x) := by
  have hlocal (p : Point 2) (hp : p∈S) :
      (∑x∈leftWordBall p (H*r),f x)=∑x∈T,if x∈leftWordBall p (H*r) then f x else 0 := by
    rw [←Finset.sum_filter]
    have he : T.filter (fun x => x∈leftWordBall p (H*r))=leftWordBall p (H*r) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hcontain p hp h,h⟩⟩
    rw [he]
  calc
    _=∑p∈S,∑x∈T,if x∈leftWordBall p (H*r) then f x else 0 :=
      Finset.sum_congr rfl (fun p hp => hlocal p hp)
    _=∑x∈T,∑p∈S,if x∈leftWordBall p (H*r) then f x else 0 := Finset.sum_comm
    _≤∑x∈T,(overlapConstant H : ℝ)*f x := by
      apply Finset.sum_le_sum
      intro x _hx
      have hc : ((S.filter (fun p => x∈leftWordBall p (H*r))).card : ℝ)≤(overlapConstant H : ℝ) := by
        exact_mod_cast neighborhood_multiplicity hr hsep x
      rw [←Finset.sum_filter]
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (hf x)
    _=(overlapConstant H : ℝ)*(∑x∈T,f x) := (Finset.mul_sum _ _ _).symm

end
end RicciVerification.L1WordBallOverlap

#print axioms RicciVerification.L1WordBallOverlap.overlapConstant
#print axioms RicciVerification.L1WordBallOverlap.actual_center_packing
#print axioms RicciVerification.L1WordBallOverlap.neighborhood_multiplicity
#print axioms RicciVerification.L1WordBallOverlap.finite_overlap_sum
