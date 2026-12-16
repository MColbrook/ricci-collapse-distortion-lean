module

public import RicciVerification.LatticeCoarseCells
public import RicciVerification.LatticePaths
public import RicciVerification.L1WordBallPacking
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite representatives for the actual ordered source coarse cells.
This file implements the explicitly identified unexecuted mathematical_review
AI draft supplied to the primary agent. Its author participated in upstream
coarse-cell planning and is excluded from independent complete-body reviews
of this implementation. No Lean or native check was run by the draft author.

The finite encoding follows the owned LatticeCounting pattern. Canonical
finite-type/cardinality APIs retain Mario Carneiro's and Aaron Anderson's
original Apache2 attribution; integer conversion and proof-producing tactics
retain their pinned Mathlib/Lean attribution. Actual signed-horizontal words
and their multiplication order are supplied by LatticePaths.
No coarse-center packing, multiscale nesting or NY endpoint is asserted. -/
@[expose] public section
set_option autoImplicit false

namespace RicciVerification.Lattice
noncomputable section

/-- Horizontal residues have k choices; the central residue has k squared choices. -/
abbrev CoarseCode (m k : ℕ) :=
  (Fin m → Fin k) × ((Fin m → Fin k) × Fin (k*k))

def coarseRepresentativePoint {m k : ℕ}
    (b : CoarseCode m k) : Point m :=
  ⟨fun j => ((b.1 j : ℕ) : ℤ),
   fun j => ((b.2.1 j : ℕ) : ℤ),
   ((b.2.2 : ℕ) : ℤ)⟩

theorem coarseRepresentativePoint_injective (m k : ℕ) :
    Function.Injective (@coarseRepresentativePoint m k) := by
  intro b c he
  apply Prod.ext
  · funext j
    apply Fin.ext
    have h := congrArg (fun p : Point m => p.x j) he
    dsimp [coarseRepresentativePoint] at h
    exact_mod_cast h
  · apply Prod.ext
    · funext j
      apply Fin.ext
      have h := congrArg (fun p : Point m => p.y j) he
      dsimp [coarseRepresentativePoint] at h
      exact_mod_cast h
    · apply Fin.ext
      have h := congrArg (fun p : Point m => p.z) he
      dsimp [coarseRepresentativePoint] at h
      exact_mod_cast h

def coarseRepresentativeEmbedding (m k : ℕ) :
    CoarseCode m k ↪ Point m :=
  ⟨@coarseRepresentativePoint m k,
    coarseRepresentativePoint_injective m k⟩

theorem coarseRepresentativePoint_isCoarse {m k : ℕ}
    (b : CoarseCode m k) :
    IsCoarseRemainder (k : ℤ) (coarseRepresentativePoint b) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    constructor
    · change (0 : ℤ) ≤ ((b.1 j : ℕ) : ℤ)
      exact_mod_cast Nat.zero_le (b.1 j : ℕ)
    · change ((b.1 j : ℕ) : ℤ) < (k : ℤ)
      exact_mod_cast (b.1 j).isLt
  · intro j
    constructor
    · change (0 : ℤ) ≤ ((b.2.1 j : ℕ) : ℤ)
      exact_mod_cast Nat.zero_le (b.2.1 j : ℕ)
    · change ((b.2.1 j : ℕ) : ℤ) < (k : ℤ)
      exact_mod_cast (b.2.1 j).isLt
  · change (0 : ℤ) ≤ ((b.2.2 : ℕ) : ℤ)
    exact_mod_cast Nat.zero_le (b.2.2 : ℕ)
  · change ((b.2.2 : ℕ) : ℤ) < (k : ℤ)*(k : ℤ)
    exact_mod_cast b.2.2.isLt

def coarseIndex {K : ℕ} (a : ℤ)
    (ha : 0 ≤ a ∧ a < (K : ℤ)) : Fin K :=
  ⟨a.toNat, by omega⟩

theorem coarseIndex_decode {K : ℕ} (a : ℤ)
    (ha : 0 ≤ a ∧ a < (K : ℤ)) :
    (((coarseIndex a ha : Fin K) : ℕ) : ℤ) = a := by
  change (a.toNat : ℤ) = a
  exact Int.toNat_of_nonneg ha.1

def coarseCodeOfPoint {m k : ℕ} (c : Point m)
    (hc : IsCoarseRemainder (k : ℤ) c) : CoarseCode m k :=
  ((fun j => coarseIndex (c.x j) (hc.1 j)),
   (fun j => coarseIndex (c.y j) (hc.2.1 j)),
   coarseIndex (K := k*k) c.z
     ⟨hc.2.2.1,
       by simpa only [Nat.cast_mul] using hc.2.2.2⟩)

theorem coarseCodeOfPoint_decode {m k : ℕ} (c : Point m)
    (hc : IsCoarseRemainder (k : ℤ) c) :
    coarseRepresentativePoint (coarseCodeOfPoint c hc) = c := by
  apply Point.ext
  · funext j
    exact coarseIndex_decode (c.x j) (hc.1 j)
  · funext j
    exact coarseIndex_decode (c.y j) (hc.2.1 j)
  · exact coarseIndex_decode c.z
      ⟨hc.2.2.1,
        by simpa only [Nat.cast_mul] using hc.2.2.2⟩

def coarseRemainderEquiv (m k : ℕ) :
    CoarseCode m k ≃
      {c : Point m // IsCoarseRemainder (k : ℤ) c} where
  toFun b :=
    ⟨coarseRepresentativePoint b,
      coarseRepresentativePoint_isCoarse b⟩
  invFun c := coarseCodeOfPoint c.val c.property
  left_inv b := by
    apply coarseRepresentativePoint_injective m k
    exact coarseCodeOfPoint_decode
      (coarseRepresentativePoint b)
      (coarseRepresentativePoint_isCoarse b)
  right_inv c := by
    apply Subtype.ext
    exact coarseCodeOfPoint_decode c.val c.property

def coarseRepresentatives (m k : ℕ) : Finset (Point m) :=
  Finset.univ.map (coarseRepresentativeEmbedding m k)

theorem mem_coarseRepresentatives {m k : ℕ} (c : Point m) :
    c ∈ coarseRepresentatives m k ↔
      IsCoarseRemainder (k : ℤ) c := by
  constructor
  · intro hc
    obtain ⟨b,_hb,he⟩ := Finset.mem_map.mp hc
    change coarseRepresentativePoint b = c at he
    rw [← he]
    exact coarseRepresentativePoint_isCoarse b
  · intro hc
    apply Finset.mem_map.mpr
    refine ⟨coarseCodeOfPoint c hc,Finset.mem_univ _,?_⟩
    exact coarseCodeOfPoint_decode c hc

theorem coarseCode_card (m k : ℕ) :
    Nat.card (CoarseCode m k) = k^(2*m+2) := by
  rw [Nat.card_eq_fintype_card]
  simp only [CoarseCode, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  rw [show 2*m+2 = m+m+2 by omega,
    pow_add, pow_add, pow_two]
  ring

theorem coarseRepresentatives_card (m k : ℕ) :
    (coarseRepresentatives m k).card = k^(2*m+2) := by
  rw [coarseRepresentatives, Finset.card_map, Finset.card_univ]
  simpa only [Nat.card_eq_fintype_card] using coarseCode_card m k

theorem coarseRemainder_card (m k : ℕ) :
    Nat.card {c : Point m // IsCoarseRemainder (k : ℤ) c} =
      k^(2*m+2) :=
  (Nat.card_congr (coarseRemainderEquiv m k)).symm.trans
    (coarseCode_card m k)

theorem coarseRemainders_finite (m k : ℕ) :
    {c : Point m | IsCoarseRemainder (k : ℤ) c}.Finite := by
  have he :
      {c : Point m | IsCoarseRemainder (k : ℤ) c} =
        (coarseRepresentatives m k : Set (Point m)) := by
    ext c
    exact (mem_coarseRepresentatives c).symm
  rw [he]
  exact (coarseRepresentatives m k).finite_toSet

/-- An interface with the actual integer-valued scale. -/
def coarseRepresentativesInt (m : ℕ) (k : ℤ) :
    Finset (Point m) :=
  coarseRepresentatives m k.toNat

theorem mem_coarseRepresentativesInt (m : ℕ) {k : ℤ}
    (hk : 0 < k) (c : Point m) :
    c ∈ coarseRepresentativesInt m k ↔ IsCoarseRemainder k c := by
  have hcast : (k.toNat : ℤ) = k :=
    Int.toNat_of_nonneg hk.le
  simpa only [coarseRepresentativesInt, hcast] using
    (mem_coarseRepresentatives (m := m) (k := k.toNat) c)

theorem coarseRepresentativesInt_card (m : ℕ) {k : ℤ}
    (hk : 0 < k) :
    ((coarseRepresentativesInt m k).card : ℤ) =
      k^(2*m+2) := by
  have hcast : (k.toNat : ℤ) = k :=
    Int.toNat_of_nonneg hk.le
  rw [coarseRepresentativesInt, coarseRepresentatives_card,
    Nat.cast_pow, hcast]

/-- The original factorization order is retained for every signed point. -/
theorem exists_unique_finite_coarse_left_cell
    {m : ℕ} {k : ℤ} (hk : 0 < k) (p : Point m) :
    ∃! qc : Point m × Point m,
      qc.2 ∈ coarseRepresentativesInt m k ∧
        integerDilate k qc.1 * qc.2 = p := by
  simpa only [mem_coarseRepresentativesInt m hk] using
    exists_unique_coarse_left_cell hk p

/-- Actual H5 horizontal-word reachability of each remainder. -/
theorem coarseRepresentative_mem_wordBall
    {k : ℕ} (hk : 1 ≤ k) {c : Point 2}
    (hc : IsCoarseRemainder (k : ℤ) c) :
    c ∈ wordBall 2 (14*k) := by
  have hx (j : Fin 2) : (c.x j).natAbs ≤ k := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,
      abs_of_nonneg (hc.1 j).1] using (hc.1 j).2.le
  have hy (j : Fin 2) : (c.y j).natAbs ≤ k := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,
      abs_of_nonneg (hc.2.1 j).1] using (hc.2.1 j).2.le
  have hz : c.z.natAbs ≤ k^2 := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,
      abs_of_nonneg hc.2.2.1, Nat.cast_pow, pow_two, Nat.cast_mul]
      using hc.2.2.2.le
  exact wordBall_mono (by omega)
    (coordinate_box_mem_wordBall (0 : Fin 2) k c hx hy hz)

theorem coarseRepresentative_word_exists
    {k : ℕ} (hk : 1 ≤ k) {c : Point 2}
    (hc : IsCoarseRemainder (k : ℤ) c) :
    ∃ w : List (Letter 2),
      w.length ≤ 14*k ∧ evaluate w = c := by
  exact coarseRepresentative_mem_wordBall hk hc

/-- No sign restriction is imposed on the original point p. -/
theorem coarseRemainder_mem_wordBall
    {k : ℕ} (hk : 1 ≤ k) (p : Point 2) :
    coarseRemainder (k : ℤ) p ∈ wordBall 2 (14*k) := by
  have hkZ : (0 : ℤ) < k := by omega
  exact coarseRepresentative_mem_wordBall hk
    (coarseRemainder_isCoarse hkZ p)

theorem coarseRepresentativeInt_mem_wordBall
    {k : ℤ} (hk : 0 < k) {c : Point 2}
    (hc : IsCoarseRemainder k c) :
    c ∈ wordBall 2 (14*k.toNat) := by
  have hkN : 1 ≤ k.toNat := by omega
  have hcast : (k.toNat : ℤ) = k :=
    Int.toNat_of_nonneg hk.le
  apply coarseRepresentative_mem_wordBall hkN
  simpa only [hcast] using hc

/-- Translation is on the left, matching the owned coarse decomposition. -/
theorem coarseRepresentative_left_mem
    {k : ℕ} (hk : 1 ≤ k) (a : Point 2) {c : Point 2}
    (hc : IsCoarseRemainder (k : ℤ) c) :
    a*c ∈ RicciVerification.L1Perimeter.leftWordBall a (14*k) := by
  apply (RicciVerification.L1Perimeter.mem_leftWordBall a (a*c)).2
  simpa only [inv_mul_cancel_left] using
    coarseRepresentative_mem_wordBall hk hc

theorem coarseRepresentatives_left_subset
    {k : ℕ} (hk : 1 ≤ k) (a : Point 2) :
    (coarseRepresentatives 2 k).map (Equiv.mulLeft a).toEmbedding ⊆
      RicciVerification.L1Perimeter.leftWordBall a (14*k) := by
  intro p hp
  obtain ⟨c,hc,he⟩ := Finset.mem_map.mp hp
  change a*c = p at he
  rw [← he]
  exact coarseRepresentative_left_mem hk a
    ((mem_coarseRepresentatives c).mp hc)

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.CoarseCode
#print axioms RicciVerification.Lattice.coarseRepresentativePoint
#print axioms RicciVerification.Lattice.coarseRepresentativePoint_injective
#print axioms RicciVerification.Lattice.coarseRepresentativeEmbedding
#print axioms RicciVerification.Lattice.coarseRepresentativePoint_isCoarse
#print axioms RicciVerification.Lattice.coarseIndex
#print axioms RicciVerification.Lattice.coarseIndex_decode
#print axioms RicciVerification.Lattice.coarseCodeOfPoint
#print axioms RicciVerification.Lattice.coarseCodeOfPoint_decode
#print axioms RicciVerification.Lattice.coarseRemainderEquiv
#print axioms RicciVerification.Lattice.coarseRepresentatives
#print axioms RicciVerification.Lattice.mem_coarseRepresentatives
#print axioms RicciVerification.Lattice.coarseCode_card
#print axioms RicciVerification.Lattice.coarseRepresentatives_card
#print axioms RicciVerification.Lattice.coarseRemainder_card
#print axioms RicciVerification.Lattice.coarseRemainders_finite
#print axioms RicciVerification.Lattice.coarseRepresentativesInt
#print axioms RicciVerification.Lattice.mem_coarseRepresentativesInt
#print axioms RicciVerification.Lattice.coarseRepresentativesInt_card
#print axioms RicciVerification.Lattice.exists_unique_finite_coarse_left_cell
#print axioms RicciVerification.Lattice.coarseRepresentative_mem_wordBall
#print axioms RicciVerification.Lattice.coarseRepresentative_word_exists
#print axioms RicciVerification.Lattice.coarseRemainder_mem_wordBall
#print axioms RicciVerification.Lattice.coarseRepresentativeInt_mem_wordBall
#print axioms RicciVerification.Lattice.coarseRepresentative_left_mem
#print axioms RicciVerification.Lattice.coarseRepresentatives_left_subset