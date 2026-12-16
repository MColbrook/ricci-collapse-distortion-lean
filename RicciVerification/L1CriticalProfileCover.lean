module

public import RicciVerification.L1RegularBoxCritical
public import RicciVerification.L1WordEnergyCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual finite profile covers preserve the original regularity horizon.

Author: primary Codex AI. This reuses the actual source maximal-net and
word-volume proofs, integer-box geometry, local-vector norm monotonicity,
finite-cover counting and inverse-square tail/truncation. Canonical finite
sum, norm_sum_le, casts, powers and proof-producing algebra interfaces retain
their pinned Lean/Mathlib Apache 2.0 attribution and original contributors.

A source integerBox(2r) need not lie in a word ball of radius r. We construct
an actual finite radius-2s word-ball cover from separated centers inside that
box, with card bounded by 2*32^6*243*(28M+1)^6 when r<=M*s. Each cover ball lies
in its actual translated integerBox(2s). Nonnegative profile counting and the
finite Euclidean triangle inequality sum the true local vectors. The already
proved box tail extends each SMALL-box critical bound to every finite K.

Consequently a bound on actual critical profiles at the smaller boxes gives
a true critical-box bound at r, with an explicit absolute cover factor. The
small-box profile bound remains an explicit hypothesis of this reduction;
no corona or all-cut NY conclusion is assumed elsewhere or asserted here.
This permits later use of the SAME original regularity horizon at all centers,
without falsely placing integerBox(2r) inside radius r or enlarging 14r.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1CriticalProfileCover
noncomputable section
open Lattice L1Perimeter
attribute [local instance] Classical.propDecidable

theorem local_perimeter_cover {I : Type*} [DecidableEq I] {m : ℕ}
    (A T : Finset (Point m)) (S : Finset I) (U : I → Finset (Point m))
    (hcover : ∀x∈T,∃i∈S,x∈U i) (g : Point m) :
    rightLocalCutPerimeter A T g≤∑i∈S,rightLocalCutPerimeter A (U i) g :=
  finite_cover_nonnegative_sum T S U
    (fun x => |cutIndicator A (x*g)-cutIndicator A x|) (fun _ => abs_nonneg _) hcover

theorem local_vector_cover {I : Type*} [DecidableEq I] {m : ℕ}
    (A T : Finset (Point m)) (S : Finset I) (U : I → Finset (Point m))
    (hcover : ∀x∈T,∃i∈S,x∈U i) (K : ℕ) :
    ‖localCutVerticalVector A T K‖≤∑i∈S,‖localCutVerticalVector A (U i) K‖ := by
  have heval (F : Finset I) (k : Fin K) :
      (∑i∈F,localCutVerticalVector A (U i) K) k=
        ∑i∈F,localCutVerticalVector A (U i) K k := by
    induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,PiLp.zero_apply]
    | @insert i F hi ih => simp only [Finset.sum_insert hi,PiLp.add_apply,ih]
  have hdom : ‖localCutVerticalVector A T K‖≤‖∑i∈S,localCutVerticalVector A (U i) K‖ := by
    apply finite_ltwo_norm_mono _ _ (localCutVerticalVector_nonneg A T K)
    intro k
    rw [heval]
    simp only [localCutVerticalVector,PiLp.toLp_apply]
    rw [←Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (local_perimeter_cover A T S U hcover (central m ((k.val+1 : ℕ) : ℤ)))
      (Nat.cast_nonneg _)
  exact hdom.trans (norm_sum_le _ _)

def profileCoverConstant (M : ℕ) : ℕ := 2*32^6*243*(28*M+1)^6

theorem separated_box_net_card {r s M : ℕ} (hr : 1≤r) (hs : 1≤s)
    (hcap : r≤M*s) (S : Finset (Point 2)) (hS : S⊆integerBox 2 (2*r))
    (hsep : WordSeparated s S) : S.card≤profileCoverConstant M := by
  have hcenters (p : Point 2) (hp : p∈S) : p∈wordBall 2 (28*r) := by
    simpa only [show 14*(2*r)=28*r by omega] using
      integerBox_mem_wordBall (show 1≤2*r by omega) (hS hp)
  have hpack := word_separated_packing_card S hcenters hsep
  have hlo : s^6≤2*32^6*wordBallCard 2 s := by
    simpa using wordBallCard_lower_power (m:=2) (by omega) (by omega) s
  have hscale : 28*r+s≤(28*M+1)*s := by nlinarith only [hcap]
  have hup : wordBallCard 2 (28*r+s)≤243*((28*M+1)*s)^6 := by
    have h := wordBallCard_upper_power 2 (28*r+s) (by omega)
    norm_num only [show 2*2+1=5 by omega,show 2*2+2=6 by omega,show (3 : ℕ)^5=243 by norm_num] at h
    exact h.trans (Nat.mul_le_mul_left 243 (Nat.pow_le_pow_left hscale 6))
  have hmul : S.card*s^6≤profileCoverConstant M*s^6 := by
    calc
      _ ≤ S.card*(2*32^6*wordBallCard 2 s) := Nat.mul_le_mul_left S.card hlo
      _ = (2*32^6)*(S.card*wordBallCard 2 s) := by ring
      _ ≤ (2*32^6)*wordBallCard 2 (28*r+s) := Nat.mul_le_mul_left _ hpack
      _ ≤ (2*32^6)*(243*((28*M+1)*s)^6) := Nat.mul_le_mul_left _ hup
      _ = profileCoverConstant M*s^6 := by unfold profileCoverConstant;ring
  have hleft : s^6*S.card≤s^6*profileCoverConstant M := by
    simpa only [Nat.mul_comm] using hmul
  exact Nat.le_of_mul_le_mul_left hleft (by positivity)

/-- The cover and its absolute cardinality are constructed from actual words. -/
theorem exists_critical_box_cover (a : Point 2) {r s M : ℕ}
    (hr : 1≤r) (hs : 1≤s) (hcap : r≤M*s) :
    ∃S : Finset (Point 2),S⊆integerBox 2 (2*r) ∧ S.card≤profileCoverConstant M ∧
      ∀x∈a • integerBox 2 (2*r),∃p∈S,x∈(a*p) • integerBox 2 (2*s) := by
  obtain ⟨S,hS,hsep,hcover⟩ := exists_word_separated_net (integerBox 2 (2*r)) s
  refine ⟨S,hS,separated_box_net_card hr hs hcap S hS hsep,?_⟩
  intro x hx
  obtain ⟨q,hq,hqx⟩ := Finset.mem_smul_finset.mp hx
  change a*q=x at hqx
  obtain ⟨p,hp,hpq⟩ := hcover q hq
  refine ⟨p,hp,?_⟩
  have hw : x∈leftWordBall (a*p) (2*s) := by
    apply (mem_leftWordBall (a*p) x).mpr
    rw [←hqx]
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hpq
  exact (source_integer_box_geometry (a*p) (show 1≤2*s by omega)).1 hw

/-- The local profile hypothesis is the remaining geometric input, not an axiom. -/
theorem critical_profile_of_local_boxes
    (A : Finset (Point 2)) (a : Point 2) {r s M : ℕ}
    (hr : 1≤r) (hs : 1≤s) (hsr : s≤r) (hcap : r≤M*s)
    (L : ℝ) (hL : 0≤L)
    (hlocal : ∀b : Point 2,‖localCutVerticalVector A (b • integerBox 2 (2*s)) ((2*s)^2)‖≤
      L*((2*s : ℕ) : ℝ)^5) (K : ℕ) :
    ‖localCutVerticalVector A (a • integerBox 2 (2*r)) K‖≤
      32*(profileCoverConstant M : ℝ)*(L+486)*(r : ℝ)^5 := by
  obtain ⟨S,_hS,hcard,hcover⟩ := exists_critical_box_cover a hr hs hcap
  have hq (p : Point 2) :
      ‖localCutVerticalVector A ((a*p) • integerBox 2 (2*s)) K‖≤
        (L+486)*((2*s : ℕ) : ℝ)^5 := by
    have ht := localCutVerticalVector_box_truncation A (a*p) (show 1≤2*s by omega) K
    have hl := hlocal (a*p)
    nlinarith only [ht,hl]
  have hc : (S.card : ℝ)≤(profileCoverConstant M : ℝ) := by exact_mod_cast hcard
  have hpow : ((2*s : ℕ) : ℝ)^5≤32*(r : ℝ)^5 := by
    have h := Nat.pow_le_pow_left (show 2*s≤2*r by omega) 5
    have hc' : (((2*s : ℕ) : ℝ))^5≤(((2*r : ℕ) : ℝ))^5 := by exact_mod_cast h
    push_cast at hc' ⊢
    nlinarith only [hc']
  calc
    _ ≤ ∑p∈S,‖localCutVerticalVector A ((a*p) • integerBox 2 (2*s)) K‖ :=
      local_vector_cover A (a • integerBox 2 (2*r)) S
        (fun p => (a*p) • integerBox 2 (2*s)) hcover K
    _ ≤ ∑_p∈S,(L+486)*((2*s : ℕ) : ℝ)^5 := Finset.sum_le_sum (fun p _ => hq p)
    _ = (S.card : ℝ)*((L+486)*((2*s : ℕ) : ℝ)^5) := by simp
    _ ≤ (profileCoverConstant M : ℝ)*((L+486)*((2*s : ℕ) : ℝ)^5) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 32*(profileCoverConstant M : ℝ)*(L+486)*(r : ℝ)^5 := by
      have hm := mul_le_mul_of_nonneg_left hpow
        (by positivity : 0≤(profileCoverConstant M : ℝ)*(L+486))
      nlinarith only [hm]

/-- A concrete shrunken scale exists whenever the original radius is large enough. -/
theorem shrunk_radius_spec {r M : ℕ} (hM : 1≤M) (hr : M≤r) :
    1≤r/M ∧ r/M≤r ∧ r≤(2*M)*(r/M) := by
  have hpos : 0<M := by omega
  have hs : 1≤r/M := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hr)
  have hself : r/M≤r := Nat.div_le_self r M
  have hrem := Nat.mod_lt r hpos
  have hid := Nat.mod_add_div r M
  have hprod : M≤M*(r/M) := by simpa only [mul_one] using Nat.mul_le_mul_left M hs
  exact ⟨hs,hself,by nlinarith only [hrem,hid,hprod]⟩

end
end RicciVerification.L1CriticalProfileCover

#print axioms RicciVerification.L1CriticalProfileCover.local_perimeter_cover
#print axioms RicciVerification.L1CriticalProfileCover.local_vector_cover
#print axioms RicciVerification.L1CriticalProfileCover.profileCoverConstant
#print axioms RicciVerification.L1CriticalProfileCover.separated_box_net_card
#print axioms RicciVerification.L1CriticalProfileCover.exists_critical_box_cover
#print axioms RicciVerification.L1CriticalProfileCover.critical_profile_of_local_boxes
#print axioms RicciVerification.L1CriticalProfileCover.shrunk_radius_spec
