module

public import RicciVerification.IntegerBadTriples
public import RicciVerification.L1ProjectedOrbitSlices
public import RicciVerification.L1SourceOrbitRuns
public import RicciVerification.L1SourceRunCharges
public import RicciVerification.L1WordBallPacking
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual integer-orbit bad triples and localized source endpoint charges.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream integer runs, finite monotone approximation,
source directions, endpoint budgets and continuum sampling planning,
and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or
Comparator.

The actual finite projected orbit slice is used, with the exact source
order p*g^n. Its translated tag n is the source tag at that actual point.
Run-scale covariance is proved ONLY at a genuine run tag, using the
owned integer translation identities. The endpoint region is the actual
finite union of p*g^n for p in P and n in the tag window I.

For each fixed integer n, right multiplication by g^n is injective on
the finite anchor set. The actual integer local charges are expanded
as finite indicator sums, the anchor/offset sums are exchanged, and
this injection bounds each offset count by the source endpoint charge.
Thus the multiplicity is at most I.card, with no quotient, orbit
representatives, disjoint-coset premise or cross-direction disjointness.

The actual integer-window triple bound is then summed with coefficient
6 and its explicit finite scale set range(log2((v-u).toNat)+1).
Weighted source charges remain displayed. Further bounds use only the
finite largest weight and the proved coefficient-one source endpoint
budgets; they do not turn endpoint counts into scale-uniform weighted
profiles. The factors Icc.card^2, Ico.card and the largest dyadic weight
are all retained. No averaging, vanishing count, monotonicity,
classification, corona or Naor--Young conclusion is asserted.

For completeness actual words give pow/zpow radius n.natAbs*d. Hence
the endpoint region lies in leftWordBall center (R+M*d) when its anchors
lie in radius R, its offsets have natAbs<=M, and g has actual word cost
at most d. This is proved from the owned multiplication/inverse word
constructors, not postulated. Every natural rank is included; the
nonzero-projection hypothesis is retained for finite orbit slices, so
the rank-zero projected application has no admissible direction.

IntegerBadTriples, actual source slices, run translations and endpoint
budgets retain primary/upstream separately recorded provenance.
Canonical finite filter/image/union cardinality and finite-sum
interchanges retain Johannes Holzl's, Leonardo de Moura's, Jeremy
Avigad's and the original pinned Lean/Mathlib contributors' Apache2
attribution. Logarithm APIs retain Simon Hudon's, Yael Dillies's and
Yury Kudryashov's attribution. Group cancellation, powers and owned
word constructions retain their original attribution through imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Finset
open scoped BigOperators

namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice IntegerRuns

def orbitEndpointRegion {m : ℕ} (P : Finset (Point m)) (g : Point m)
    (I : Finset ℤ) : Finset (Point m) := by
  classical
  exact P.biUnion (fun p => I.image (fun n => p*g^n))

theorem mem_orbitEndpointRegion {m : ℕ} (P : Finset (Point m)) (g : Point m)
    (I : Finset ℤ) (q : Point m) :
    q∈orbitEndpointRegion P g I ↔ ∃p∈P,∃n∈I,p*g^n=q := by
  classical
  simp only [orbitEndpointRegion,Finset.mem_biUnion,Finset.mem_image]

theorem sourceOrbitRunTag_iff_slice_tag {m : ℕ} (A : Finset (Point m))
    (p g : Point m) (hg : g.x≠0 ∨ g.y≠0) (n : ℤ) :
    p*g^n∈sourceOrbitRunTags A g hg ↔ n∈runTags (projectedOrbitSlice A p g hg) := by
  rw [mem_sourceOrbitRunTags,projectedOrbitSlice_translate,mem_runTags_translate]
  simp only [zero_add]

theorem sourceRunScale_at_slice_tag {m : ℕ} (A : Finset (Point m))
    (p g : Point m) (hg : g.x≠0 ∨ g.y≠0) (n : ℤ)
    (hn : n∈runTags (projectedOrbitSlice A p g hg)) :
    sourceRunScale A g hg (p*g^n)=runScale (projectedOrbitSlice A p g hg) n := by
  unfold sourceRunScale
  rw [projectedOrbitSlice_translate]
  have htag : (0 : ℤ)+n∈runTags (projectedOrbitSlice A p g hg) := by
    simpa only [zero_add] using hn
  simpa only [zero_add] using
    (runScale_translate (S:=projectedOrbitSlice A p g hg) (k:=n) (p:=0) htag)

def orbitAnchorTags {m : ℕ} (A P : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (I : Finset ℤ) (j : ℕ) (n : ℤ) :
    Finset (Point m) := by
  classical
  exact P.filter (fun p => n∈localRunTags (projectedOrbitSlice A p g hg) I j)

theorem mem_orbitAnchorTags {m : ℕ} (A P : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (I : Finset ℤ) (j : ℕ) (n : ℤ) (p : Point m) :
    p∈orbitAnchorTags A P g hg I j n ↔
      p∈P ∧ n∈localRunTags (projectedOrbitSlice A p g hg) I j := by
  classical
  exact Finset.mem_filter

theorem localRunCharge_eq_window_sum (S I : Finset ℤ) (j : ℕ) :
    localRunCharge S I j=∑n∈I,if n∈localRunTags S I j then 1 else 0 := by
  classical
  unfold localRunCharge
  apply Finset.card_eq_sum_ite
  intro n hn
  exact (Finset.mem_filter.mp hn).2.2

theorem sum_slice_localRunCharge_eq_anchorTags {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (I : Finset ℤ) (j : ℕ) :
    (∑p∈P,localRunCharge (projectedOrbitSlice A p g hg) I j)=
      ∑n∈I,(orbitAnchorTags A P g hg I j n).card := by
  classical
  calc
    _=∑p∈P,∑n∈I,if n∈localRunTags (projectedOrbitSlice A p g hg) I j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _hp
      exact localRunCharge_eq_window_sum _ I j
    _=∑n∈I,∑p∈P,if n∈localRunTags (projectedOrbitSlice A p g hg) I j then 1 else 0 :=
      Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.sum_boole]
      rfl

theorem orbitAnchorTags_card_le {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (I : Finset ℤ) (j : ℕ) (n : ℤ) :
    (orbitAnchorTags A P g hg I j n).card≤
      localSourceRunCharge A g hg (orbitEndpointRegion P g I) j := by
  classical
  change _≤(localSourceRunTags A g hg (orbitEndpointRegion P g I) j).card
  apply Finset.card_le_card_of_injOn (fun p : Point m => p*g^n)
  · intro p hp
    obtain ⟨hpP,hn⟩ := (mem_orbitAnchorTags A P g hg I j n p).mp hp
    obtain ⟨htag,hscale,hnI⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨(sourceOrbitRunTag_iff_slice_tag A p g hg n).mpr htag,?_,?_⟩
    · exact (sourceRunScale_at_slice_tag A p g hg n htag).trans hscale
    · exact (mem_orbitEndpointRegion P g I _).mpr ⟨p,hpP,n,hnI,rfl⟩
  · intro p _hp q _hq he
    exact mul_right_cancel he

theorem sum_slice_localRunCharge_le {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (I : Finset ℤ) (j : ℕ) :
    (∑p∈P,localRunCharge (projectedOrbitSlice A p g hg) I j)≤
      I.card*localSourceRunCharge A g hg (orbitEndpointRegion P g I) j := by
  rw [sum_slice_localRunCharge_eq_anchorTags]
  calc
    _≤∑_n∈I,localSourceRunCharge A g hg (orbitEndpointRegion P g I) j :=
      Finset.sum_le_sum (fun n _hn => orbitAnchorTags_card_le A P g hg I j n)
    _=_ := by simp only [Finset.sum_const,nsmul_eq_mul] <;> rfl

theorem sum_badTriples_window_dyadic_bound {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (u v : ℤ) (huv : u≤v) :
    (∑p∈P,(badTriples (projectedOrbitSlice A p g hg) (Icc u v)).card)≤
      6*(Icc u v).card^2*
        (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*(∑p∈P,localRunCharge (projectedOrbitSlice A p g hg) (Ico u v) j)) := by
  calc
    _≤∑p∈P,6*(Icc u v).card^2*
        (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*localRunCharge (projectedOrbitSlice A p g hg) (Ico u v) j) :=
      Finset.sum_le_sum (fun p _hp =>
        badTriples_window_dyadic_bound (projectedOrbitSlice A p g hg) u v huv)
    _=6*(Icc u v).card^2*
        (∑p∈P,∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*localRunCharge (projectedOrbitSlice A p g hg) (Ico u v) j) := by
      rw [Finset.mul_sum]
    _=6*(Icc u v).card^2*
        (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          ∑p∈P,2^j*localRunCharge (projectedOrbitSlice A p g hg) (Ico u v) j) := by
      rw [Finset.sum_comm]
    _=_ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Finset.mul_sum]

theorem sum_badTriples_source_charge_bound {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (u v : ℤ) (huv : u≤v) :
    (∑p∈P,(badTriples (projectedOrbitSlice A p g hg) (Icc u v)).card)≤
      6*(Icc u v).card^2*(Ico u v).card*
        (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j) := by
  have hstart := sum_badTriples_window_dyadic_bound A P g hg u v huv
  have hsum :
      (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
        2^j*(∑p∈P,localRunCharge (projectedOrbitSlice A p g hg) (Ico u v) j))≤
      (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
        2^j*((Ico u v).card*
          localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j)) := by
    apply Finset.sum_le_sum
    intro j _hj
    exact Nat.mul_le_mul_left _ (sum_slice_localRunCharge_le A P g hg (Ico u v) j)
  have he :
      (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
        2^j*((Ico u v).card*
          localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j))=
      (Ico u v).card*(∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
        2^j*localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  calc
    _≤6*(Icc u v).card^2*
        (∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*((Ico u v).card*
            localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j)) :=
      hstart.trans (Nat.mul_le_mul_left _ hsum)
    _=_ := by rw [he]; ring

theorem weighted_source_run_endpoint_budget {m : ℕ}
    (A T : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (J : Finset ℕ) (K : ℕ) (hJ : ∀j∈J,j≤K) :
    (∑j∈J,2^j*localSourceRunCharge A g hg T j)≤
      2^K*((orbitCrossings A g)∩T).card := by
  calc
    _≤∑j∈J,2^K*localSourceRunCharge A g hg T j := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (hJ j hj))
    _=2^K*(∑j∈J,localSourceRunCharge A g hg T j) := by rw [Finset.mul_sum]
    _≤_ := Nat.mul_le_mul_left _ (local_source_run_endpoint_budget A g hg T J)

theorem weighted_source_run_boundary_budget {m : ℕ}
    (A T : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (J : Finset ℕ) (K : ℕ) (hJ : ∀j∈J,j≤K) :
    (∑j∈J,2^j*localSourceRunCharge A g hg T j)≤
      2^K*rightBoundaryCard A g := by
  calc
    _≤∑j∈J,2^K*localSourceRunCharge A g hg T j := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (hJ j hj))
    _=2^K*(∑j∈J,localSourceRunCharge A g hg T j) := by rw [Finset.mul_sum]
    _≤_ := Nat.mul_le_mul_left _ (source_run_endpoint_boundary_budget A g hg T J)

theorem sum_badTriples_crossing_bound {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (u v : ℤ) (huv : u≤v) :
    (∑p∈P,(badTriples (projectedOrbitSlice A p g hg) (Icc u v)).card)≤
      6*(Icc u v).card^2*(Ico u v).card*2^(Nat.log2 (v-u).toNat)*
        ((orbitCrossings A g)∩(orbitEndpointRegion P g (Ico u v))).card := by
  have hJ : ∀j∈Finset.range (Nat.log2 (v-u).toNat+1),j≤Nat.log2 (v-u).toNat := by
    intro j hj
    have h := Finset.mem_range.mp hj
    omega
  have h := weighted_source_run_endpoint_budget A (orbitEndpointRegion P g (Ico u v))
    g hg (Finset.range (Nat.log2 (v-u).toNat+1)) (Nat.log2 (v-u).toNat) hJ
  calc
    _≤6*(Icc u v).card^2*(Ico u v).card*
        (2^(Nat.log2 (v-u).toNat)*
          ((orbitCrossings A g)∩(orbitEndpointRegion P g (Ico u v))).card) :=
      (sum_badTriples_source_charge_bound A P g hg u v huv).trans
        (Nat.mul_le_mul_left _ h)
    _=_ := by ring

theorem sum_badTriples_boundary_bound {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (u v : ℤ) (huv : u≤v) :
    (∑p∈P,(badTriples (projectedOrbitSlice A p g hg) (Icc u v)).card)≤
      6*(Icc u v).card^2*(Ico u v).card*2^(Nat.log2 (v-u).toNat)*rightBoundaryCard A g := by
  have hJ : ∀j∈Finset.range (Nat.log2 (v-u).toNat+1),j≤Nat.log2 (v-u).toNat := by
    intro j hj
    have h := Finset.mem_range.mp hj
    omega
  have h := weighted_source_run_boundary_budget A (orbitEndpointRegion P g (Ico u v))
    g hg (Finset.range (Nat.log2 (v-u).toNat+1)) (Nat.log2 (v-u).toNat) hJ
  calc
    _≤6*(Icc u v).card^2*(Ico u v).card*
        (2^(Nat.log2 (v-u).toNat)*rightBoundaryCard A g) :=
      (sum_badTriples_source_charge_bound A P g hg u v huv).trans
        (Nat.mul_le_mul_left _ h)
    _=_ := by ring

theorem source_pow_mem_wordBall {m d : ℕ} {g : Point m}
    (hg : g∈wordBall m d) (n : ℕ) : g^n∈wordBall m (n*d) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.zero_mul] using one_mem_wordBall m 0
  | succ n ih =>
      have h := mul_mem_wordBall ih hg
      simpa only [pow_succ,Nat.succ_mul] using h

theorem source_zpow_mem_wordBall {m d : ℕ} {g : Point m}
    (hg : g∈wordBall m d) (n : ℤ) : g^n∈wordBall m (n.natAbs*d) := by
  cases n with
  | ofNat n =>
      change g^(n : ℤ)∈wordBall m (n*d)
      rw [zpow_natCast]
      exact source_pow_mem_wordBall hg n
  | negSucc n =>
      rw [zpow_negSucc]
      exact inv_mem_wordBall (source_pow_mem_wordBall hg (n+1))

theorem orbitEndpointRegion_subset_leftWordBall {m R M d : ℕ}
    (P : Finset (Point m)) (g center : Point m) (I : Finset ℤ)
    (hP : P⊆leftWordBall center R) (hg : g∈wordBall m d)
    (hI : ∀n∈I,n.natAbs≤M) :
    orbitEndpointRegion P g I⊆leftWordBall center (R+M*d) := by
  intro q hq
  obtain ⟨p,hp,n,hn,rfl⟩ := (mem_orbitEndpointRegion P g I q).mp hq
  apply (mem_leftWordBall center (p*g^n)).mpr
  have hpw := (mem_leftWordBall center p).mp (hP hp)
  have hnw : g^n∈wordBall m (M*d) :=
    wordBall_mono (Nat.mul_le_mul_right d (hI n hn)) (source_zpow_mem_wordBall hg n)
  simpa only [mul_assoc] using mul_mem_wordBall hpw hnw

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.orbitEndpointRegion
#print axioms RicciVerification.L1Perimeter.mem_orbitEndpointRegion
#print axioms RicciVerification.L1Perimeter.sourceOrbitRunTag_iff_slice_tag
#print axioms RicciVerification.L1Perimeter.sourceRunScale_at_slice_tag
#print axioms RicciVerification.L1Perimeter.orbitAnchorTags
#print axioms RicciVerification.L1Perimeter.mem_orbitAnchorTags
#print axioms RicciVerification.L1Perimeter.localRunCharge_eq_window_sum
#print axioms RicciVerification.L1Perimeter.sum_slice_localRunCharge_eq_anchorTags
#print axioms RicciVerification.L1Perimeter.orbitAnchorTags_card_le
#print axioms RicciVerification.L1Perimeter.sum_slice_localRunCharge_le
#print axioms RicciVerification.L1Perimeter.sum_badTriples_window_dyadic_bound
#print axioms RicciVerification.L1Perimeter.sum_badTriples_source_charge_bound
#print axioms RicciVerification.L1Perimeter.weighted_source_run_endpoint_budget
#print axioms RicciVerification.L1Perimeter.weighted_source_run_boundary_budget
#print axioms RicciVerification.L1Perimeter.sum_badTriples_crossing_bound
#print axioms RicciVerification.L1Perimeter.sum_badTriples_boundary_bound
#print axioms RicciVerification.L1Perimeter.source_pow_mem_wordBall
#print axioms RicciVerification.L1Perimeter.source_zpow_mem_wordBall
#print axioms RicciVerification.L1Perimeter.orbitEndpointRegion_subset_leftWordBall