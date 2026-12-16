module

public import RicciVerification.LatticeCoarseSeparation
public import RicciVerification.LatticeCounting
public import RicciVerification.L1WordBallPacking
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual finite local packing of integer-dilated H5 centers.
This is newly authored, unexecuted mathematical_review AI draft code,
saved with explicit authorization after read-only inspection of the owned
LatticeCoarseSeparation, LatticeCounting and L1WordBallPacking suppliers.
The author participated in upstream coarse-cell and packing planning and
is excluded from independent complete-body review of this implementation.
No Lean, SSH, native check, logs or Comparator were run by the draft author.

All balls and signed-horizontal words are the actual owned source objects.
The proof uses exact finite translation/cardinality APIs, with original
Mathlib/Lean authorship and Apache2 attribution retained, and owned group
cancellation, actual growth estimates and disjoint-ball counting.
No coherent nesting, continuum tiling, compactness or NY endpoint is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace RicciVerification.Lattice
noncomputable section

open RicciVerification.L1Perimeter

/-- Left translation preserves the actual left-invariant word separation. -/
theorem wordSeparated_map_mulLeft {m R : ℕ}
    (a : Point m) (S : Finset (Point m))
    (hS : WordSeparated R S) :
    WordSeparated R (S.map (Equiv.mulLeft a).toEmbedding) := by
  intro g hg h hh hne hclose
  obtain ⟨p,hp,hpg⟩ := Finset.mem_map.mp hg
  obtain ⟨q,hq,hqh⟩ := Finset.mem_map.mp hh
  have hpg' : a*p=g := hpg
  have hqh' : a*q=h := hqh
  have hpq : p≠q := by
    intro he
    apply hne
    rw [←hpg',←hqh',he]
  have hclose' : p⁻¹*q∈wordBall m (2*R) := by
    rw [←hpg',←hqh'] at hclose
    simpa [mul_assoc] using hclose
  exact hS p hp q hq hpq hclose'

/-- Exact packing at an arbitrary anchor; translated centers need not
themselves be in the image of an integer dilation. -/
theorem word_separated_packing_card_left {m R L : ℕ}
    (a : Point m) (S : Finset (Point m))
    (hball : ∀g∈S,g∈leftWordBall a L)
    (hsep : WordSeparated R S) :
    S.card*wordBallCard m R≤wordBallCard m (L+R) := by
  let T : Finset (Point m) :=
    S.map (Equiv.mulLeft a⁻¹).toEmbedding
  have hTball : ∀g∈T,g∈wordBall m L := by
    intro g hg
    obtain ⟨s,hs,hsg⟩ := Finset.mem_map.mp hg
    have hsg' : a⁻¹*s=g := hsg
    rw [←hsg']
    exact (mem_leftWordBall a s).mp (hball s hs)
  have hTsep : WordSeparated R T :=
    wordSeparated_map_mulLeft a⁻¹ S hsep
  have h := word_separated_packing_card T hTball hTsep
  simpa only [T,Finset.card_map] using h

theorem wordBallCard_mono_radius {m R T : ℕ} (hRT : R≤T) :
    wordBallCard m R≤wordBallCard m T := by
  have hsub : wordBallFinset m R⊆wordBallFinset m T := by
    intro g hg
    exact (mem_wordBallFinset g).mpr
      (wordBall_mono hRT ((mem_wordBallFinset g).mp hg))
  simpa only [wordBallFinset_card] using Finset.card_le_card hsub

/-- The explicit H5 ball ratio at any positive integer factor and radius. -/
theorem wordBallCard_hfive_integer_factor {D R : ℕ}
    (hD : 1≤D) (hR : 1≤R) :
    wordBallCard 2 (D*R)≤
      (2*32^6*3^5*D^6)*wordBallCard 2 R := by
  have hDR : 1≤D*R := by
    simpa using Nat.mul_le_mul hD hR
  have hU : wordBallCard 2 (D*R)≤3^5*(D*R)^6 := by
    simpa using wordBallCard_upper_power 2 (D*R) hDR
  have hL : R^6≤2*32^6*wordBallCard 2 R := by
    simpa using wordBallCard_lower_power
      (m:=2) (by decide) (by decide) R
  calc
    wordBallCard 2 (D*R)≤(3^5*D^6)*R^6 := by
      simpa only [mul_pow,mul_assoc] using hU
    _ ≤ (3^5*D^6)*(2*32^6*wordBallCard 2 R) :=
      Nat.mul_le_mul_left _ hL
    _ = (2*32^6*3^5*D^6)*wordBallCard 2 R := by ring

def coarsePackingConstant (C : ℕ) : ℕ :=
  2*32^6*3^5*(5*C+3)^6

/-- This also covers C=0 and both small scales k=1,2. -/
theorem coarsePackingConstant_dominates_small_radius (C : ℕ) :
    3^5*(2*C+1)^6≤coarsePackingConstant C := by
  have hpow : (2*C+1)^6≤(5*C+3)^6 :=
    Nat.pow_le_pow_left (by omega) 6
  have hcoef : (1 : ℕ)≤2*32^6 := by norm_num
  calc
    3^5*(2*C+1)^6≤3^5*(5*C+3)^6 :=
      Nat.mul_le_mul_left _ hpow
    _ ≤ coarsePackingConstant C := by
      have hm := Nat.mul_le_mul_right
        (3^5*(5*C+3)^6) hcoef
      simpa only [coarsePackingConstant,one_mul,mul_assoc] using hm

/-- One explicit local bound, fixed by C before every scale, anchor and
finite set of actual integer-dilated centers. -/
theorem integerDilated_centers_local_card_bound
    (C : ℕ) {k : ℕ} (hk : 1≤k)
    (a : Point 2) (S : Finset (Point 2))
    (hcenters : ∀g∈S,∃p : Point 2,integerDilate (k : ℤ) p=g)
    (hball : ∀g∈S,g∈leftWordBall a (C*k)) :
    S.card≤2*32^6*3^5*(5*C+3)^6 := by
  change S.card≤coarsePackingConstant C
  by_cases hk3 : 3≤k
  · let R : ℕ := k/3
    have hR : 1≤R := by dsimp only [R]; omega
    have hsepR : 2*R<k := by dsimp only [R]; omega
    have hk5 : k≤5*R := by dsimp only [R]; omega
    have hsep : WordSeparated R S :=
      integerDilated_centers_wordSeparated hsepR S hcenters
    have hp :
        S.card*wordBallCard 2 R≤wordBallCard 2 (C*k+R) :=
      word_separated_packing_card_left a S hball hsep
    have hrad : C*k+R≤(5*C+3)*R := by
      calc
        C*k+R≤C*(5*R)+R :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C hk5) R
        _ = (5*C+1)*R := by ring
        _ ≤ (5*C+3)*R := Nat.mul_le_mul_right R (by omega)
    have hr :
        wordBallCard 2 ((5*C+3)*R)≤
          coarsePackingConstant C*wordBallCard 2 R := by
      simpa only [coarsePackingConstant] using
        wordBallCard_hfive_integer_factor
          (D:=5*C+3) (R:=R) (by omega) hR
    have hmul :
        S.card*wordBallCard 2 R≤
          coarsePackingConstant C*wordBallCard 2 R :=
      hp.trans ((wordBallCard_mono_radius hrad).trans hr)
    exact Nat.le_of_mul_le_mul_right hmul (wordBallCard_pos 2 R)
  · have hk2 : k≤2 := by omega
    have hsub : S⊆leftWordBall a (C*k) := by
      intro g hg
      exact hball g hg
    have hcard : S.card≤wordBallCard 2 (C*k) := by
      simpa only [leftWordBall_card] using Finset.card_le_card hsub
    have hrad : C*k≤2*C+1 := by
      calc
        C*k≤C*2 := Nat.mul_le_mul_left C hk2
        _ ≤ 2*C+1 := by omega
    have hU :
        wordBallCard 2 (2*C+1)≤3^5*(2*C+1)^6 := by
      simpa using wordBallCard_upper_power 2 (2*C+1) (by omega)
    calc
      S.card≤wordBallCard 2 (C*k) := hcard
      _ ≤ wordBallCard 2 (2*C+1) := wordBallCard_mono_radius hrad
      _ ≤ 3^5*(2*C+1)^6 := hU
      _ ≤ coarsePackingConstant C :=
        coarsePackingConstant_dominates_small_radius C

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.wordSeparated_map_mulLeft
#print axioms RicciVerification.Lattice.word_separated_packing_card_left
#print axioms RicciVerification.Lattice.wordBallCard_mono_radius
#print axioms RicciVerification.Lattice.wordBallCard_hfive_integer_factor
#print axioms RicciVerification.Lattice.coarsePackingConstant
#print axioms RicciVerification.Lattice.coarsePackingConstant_dominates_small_radius
#print axioms RicciVerification.Lattice.integerDilated_centers_local_card_bound