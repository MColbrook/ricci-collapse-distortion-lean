module

public import RicciVerification.L1SourceBadTriples
public import RicciVerification.HeisenbergSampledDefectIntegral
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-! Actual finite orbit counts control averaged sampled continuum defects.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream integer bad triples, source endpoint charges,
exact sampling and integral-counting planning, and is excluded from
independent complete-body reviews of this implementation. The author
ran no Lean, SSH, native checks, logs or Comparator.

The finite double-counting identity is proved from actual projected
slice membership and the binary cutIndicator equality/inequality
truth table. It exchanges the sum over source anchors with the sum
over ACTUAL ordered triples n0<n1<n2 from the given finite window.
Each resulting term is the actual finite badStarts cardinality with
right samples g^n0,g^n1,g^n2. No counting identity is assumed.

For H5, actual tile-index localization supplies the start region
leftWordBall 1 (14*(H+4)*r). The proved integral-per-triple estimate is
summed and then combined with the actual source-charge bound, retaining
the explicit finite dyadic range and actual expanded endpoint region.

At natural r>=1, the symmetric closed offset window has radius M*r.
Both its closed-window cardinality and its half-open tag-window
cardinality are at most (2*M+3)*r, including M=0. Dividing the summed
defect integrals by r^3 therefore gives the explicit bound
12*(2*M+3)^3 times the actual weighted source charge sum divided by r^6.
The scale set is exactly range(log2(2*M*r)+1). The factors are proved;
no error decay, vanishing counts, averaging hypothesis, direction-space
measure, monotonicity, classification or NY endpoint is assumed.

The generator is only required to have nonzero horizontal projection
for the actual finite orbit slices; arbitrary central drift is allowed.
No orbit representatives, cross-direction disjointness or word-cost
bound on g is assumed. Every natural H and M, including zero, is
included. General counting and covered-region integral identities hold
at every rank with the displayed projected-direction hypothesis.

Owned bad-triple, run-charge, exact lift and localization proofs retain
their separately recorded primary/draft provenance. Canonical finite
sums and cardinality retain Johannes Holzl's, Leonardo de Moura's,
Jeremy Avigad's and the original pinned Mathlib/Lean contributors'
Apache2 attribution. Integer intervals, casts, ordered algebra, Bochner
integrals and norm triangle APIs retain their original contributors'
attribution, including Mario Carneiro, Zhouhang Zhou, Yury Kudryashov,
Sebastien Gouezel and Remy Degenne through the explicit imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Finset MeasureTheory
open scoped BigOperators

namespace RicciVerification.L1SampledBadTriplesAverage
noncomputable section
open Lattice L1Perimeter L1Perimeter.IntegerRuns
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergTileRightAction HeisenbergLatticeSamplingLimit
open HeisenbergSampledDefectIntegral TriangleDefectStability

def orderedOffsets (I : Finset ℤ) : Finset (ℤ×(ℤ×ℤ)) :=
  (I.product (I.product I)).filter (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2)

theorem mem_orderedOffsets (I : Finset ℤ) (t : ℤ×(ℤ×ℤ)) :
    t∈orderedOffsets I ↔ t∈I.product (I.product I) ∧ t.1<t.2.1 ∧ t.2.1<t.2.2 :=
  Finset.mem_filter

theorem cutIndicator_eq_iff {m : ℕ} (A : Finset (Point m)) (p q : Point m) :
    cutIndicator A p=cutIndicator A q ↔ (p∈A ↔ q∈A) := by
  classical
  by_cases hp : p∈A <;> by_cases hq : q∈A <;> simp [cutIndicator,hp,hq]

theorem source_slice_badTriple_iff {m : ℕ} (A P : Finset (Point m))
    (p g : Point m) (hg : g.x≠0 ∨ g.y≠0) (hp : p∈P) (I : Finset ℤ)
    (t : ℤ×(ℤ×ℤ)) :
    t∈badTriples (projectedOrbitSlice A p g hg) I ↔
      t∈orderedOffsets I ∧ p∈badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2) := by
  classical
  unfold badTriples
  rw [Finset.mem_filter,mem_orderedOffsets,mem_badStarts]
  simp only [mem_projectedOrbitSlice,ne_eq,cutIndicator_eq_iff]
  tauto

theorem source_slice_badTriples_card {m : ℕ} (A P : Finset (Point m))
    (p g : Point m) (hg : g.x≠0 ∨ g.y≠0) (hp : p∈P) (I : Finset ℤ) :
    (badTriples (projectedOrbitSlice A p g hg) I).card=
      ∑t∈orderedOffsets I,
        if p∈badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2) then 1 else 0 := by
  classical
  have he :
      badTriples (projectedOrbitSlice A p g hg) I=
        (orderedOffsets I).filter
          (fun t => p∈badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2)) := by
    ext t
    constructor
    · intro ht
      exact Finset.mem_filter.mpr ((source_slice_badTriple_iff A P p g hg hp I t).mp ht)
    · intro ht
      exact (source_slice_badTriple_iff A P p g hg hp I t).mpr (Finset.mem_filter.mp ht)
  rw [he]
  exact (Finset.sum_boole _ _).symm

theorem sum_badTriples_eq_sum_badStarts {m : ℕ}
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (I : Finset ℤ) :
    (∑p∈P,(badTriples (projectedOrbitSlice A p g hg) I).card)=
      ∑t∈orderedOffsets I,(badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2)).card := by
  classical
  calc
    _=∑p∈P,∑t∈orderedOffsets I,
        if p∈badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact source_slice_badTriples_card A P p g hg hp I
    _=∑t∈orderedOffsets I,∑p∈P,
        if p∈badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2) then 1 else 0 :=
      Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro t _ht
      apply (Finset.card_eq_sum_ite ?_).symm
      intro p hp
      exact ((mem_badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2) p).mp hp).1

def sampledDefectSum {m : ℕ} (r : ℝ) (H : ℕ) (A : Finset (Point m))
    (g : Point m) (I : Finset ℤ) : ℝ :=
  ∑t∈orderedOffsets I,∫x in coordinateBox m H,triangleDefect
    (latticeSample r (g^t.1) A x)
    (latticeSample r (g^t.2.1) A x)
    (latticeSample r (g^t.2.2) A x) ∂volume

theorem sampledDefectSum_nonneg {m : ℕ} (r : ℝ) (H : ℕ)
    (A : Finset (Point m)) (g : Point m) (I : Finset ℤ) :
    0≤sampledDefectSum r H A g I := by
  unfold sampledDefectSum
  exact Finset.sum_nonneg (fun t _ht =>
    integral_nonneg (fun x => triangleDefect_nonneg _ _ _))

theorem sampledDefectSum_le_count {m H : ℕ} {r : ℝ} (hr : 0<r)
    (A P : Finset (Point m)) (g : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (I : Finset ℤ)
    (hcover : ∀x∈coordinateBox m H,scaledTileIndex r x∈P) :
    sampledDefectSum r H A g I≤
      (2/r^(2*m+2))*(((∑p∈P,
        (badTriples (projectedOrbitSlice A p g hg) I).card) : ℕ) : ℝ) := by
  classical
  unfold sampledDefectSum
  calc
    _≤∑t∈orderedOffsets I,2*(badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2)).card/
        r^(2*m+2) :=
      Finset.sum_le_sum (fun t _ht =>
        integral_sampledTriangleDefect_coordinateBox_le hr A P
          (g^t.1) (g^t.2.1) (g^t.2.2) hcover)
    _=(2/r^(2*m+2))*
        (∑t∈orderedOffsets I,((badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2)).card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _ht
      ring
    _=(2/r^(2*m+2))*
        (((∑t∈orderedOffsets I,
          (badStarts A P (g^t.1) (g^t.2.1) (g^t.2.2)).card) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    _=_ := by
      rw [sum_badTriples_eq_sum_badStarts]

theorem sampledDefectSum_H5_le_count {r : ℕ} (hr : 1≤r)
    (H : ℕ) (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    (I : Finset ℤ) :
    sampledDefectSum (r : ℝ) H A g I≤
      (2/(r : ℝ)^6)*
        (((∑p∈leftWordBall (1 : Point 2) (14*(H+4)*r),
          (badTriples (projectedOrbitSlice A p g hg) I).card) : ℕ) : ℝ) := by
  have hrR : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  exact sampledDefectSum_le_count hrR A
    (leftWordBall (1 : Point 2) (14*(H+4)*r)) g hg I
    (fun x hx => coordinateBox_scaledTileIndex_mem_leftWordBall hr H x hx)

theorem sampledDefectSum_H5_le_sourceCharges {r : ℕ} (hr : 1≤r)
    (H : ℕ) (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0)
    (u v : ℤ) (huv : u≤v) :
    sampledDefectSum (r : ℝ) H A g (Icc u v)≤
      12*((Icc u v).card : ℝ)^2*((Ico u v).card : ℝ)*
        (((∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*localSourceRunCharge A g hg
            (orbitEndpointRegion (leftWordBall (1 : Point 2) (14*(H+4)*r)) g (Ico u v)) j) : ℕ) : ℝ)/
        (r : ℝ)^6 := by
  let P := leftWordBall (1 : Point 2) (14*(H+4)*r)
  have hcount :
      (((∑p∈P,(badTriples (projectedOrbitSlice A p g hg) (Icc u v)).card) : ℕ) : ℝ)≤
      6*((Icc u v).card : ℝ)^2*((Ico u v).card : ℝ)*
        (((∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
          2^j*localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j) : ℕ) : ℝ) := by
    exact_mod_cast sum_badTriples_source_charge_bound A P g hg u v huv
  have hrR : 0≤(r : ℝ) := Nat.cast_nonneg r
  calc
    _≤(2/(r : ℝ)^6)*
        (((∑p∈P,(badTriples (projectedOrbitSlice A p g hg) (Icc u v)).card) : ℕ) : ℝ) :=
      sampledDefectSum_H5_le_count hr H A g hg (Icc u v)
    _≤(2/(r : ℝ)^6)*
        (6*((Icc u v).card : ℝ)^2*((Ico u v).card : ℝ)*
          (((∑j∈Finset.range (Nat.log2 (v-u).toNat+1),
            2^j*localSourceRunCharge A g hg (orbitEndpointRegion P g (Ico u v)) j) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount (div_nonneg (by norm_num) (pow_nonneg hrR 6))
    _=_ := by dsimp only [P]; ring

def symmetricWindow (M r : ℕ) : Finset ℤ :=
  Icc (-((M*r : ℕ) : ℤ)) ((M*r : ℕ) : ℤ)

def symmetricTagWindow (M r : ℕ) : Finset ℤ :=
  Ico (-((M*r : ℕ) : ℤ)) ((M*r : ℕ) : ℤ)

theorem symmetricWindow_card (M r : ℕ) :
    (symmetricWindow M r).card=2*M*r+1 := by
  rw [symmetricWindow,Int.card_Icc]
  have he : ((M*r : ℕ) : ℤ)+1-(-((M*r : ℕ) : ℤ))=((2*M*r+1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [he,Int.toNat_natCast]

theorem symmetricTagWindow_card (M r : ℕ) :
    (symmetricTagWindow M r).card=2*M*r := by
  rw [symmetricTagWindow,Int.card_Ico]
  have he : ((M*r : ℕ) : ℤ)-(-((M*r : ℕ) : ℤ))=((2*M*r : ℕ) : ℤ) := by
    push_cast
    ring
  rw [he,Int.toNat_natCast]

theorem symmetricWindow_width (M r : ℕ) :
    (((M*r : ℕ) : ℤ)-(-((M*r : ℕ) : ℤ))).toNat=2*M*r := by
  have he : ((M*r : ℕ) : ℤ)-(-((M*r : ℕ) : ℤ))=((2*M*r : ℕ) : ℤ) := by
    push_cast
    ring
  rw [he,Int.toNat_natCast]

theorem symmetricWindow_card_bounds {r : ℕ} (hr : 1≤r) (M : ℕ) :
    (symmetricWindow M r).card≤(2*M+3)*r ∧
      (symmetricTagWindow M r).card≤(2*M+3)*r := by
  rw [symmetricWindow_card,symmetricTagWindow_card]
  constructor <;> nlinarith only [hr]

theorem symmetricWindow_card_product_bound {r : ℕ} (hr : 1≤r) (M : ℕ) :
    ((symmetricWindow M r).card : ℝ)^2*((symmetricTagWindow M r).card : ℝ)≤
      (2*(M : ℝ)+3)^3*(r : ℝ)^3 := by
  have hb := symmetricWindow_card_bounds hr M
  have hcc : ((symmetricWindow M r).card : ℝ)≤(2*(M : ℝ)+3)*(r : ℝ) := by
    exact_mod_cast hb.1
  have hco : ((symmetricTagWindow M r).card : ℝ)≤(2*(M : ℝ)+3)*(r : ℝ) := by
    exact_mod_cast hb.2
  have hn : 0≤(2*(M : ℝ)+3)*(r : ℝ) := by positivity
  have hsq : ((symmetricWindow M r).card : ℝ)^2≤
      ((2*(M : ℝ)+3)*(r : ℝ))^2 := by
    simpa only [pow_two] using mul_le_mul hcc hcc
      (Nat.cast_nonneg (symmetricWindow M r).card) hn
  calc
    _≤((2*(M : ℝ)+3)*(r : ℝ))^2*((2*(M : ℝ)+3)*(r : ℝ)) :=
      mul_le_mul hsq hco (Nat.cast_nonneg (symmetricTagWindow M r).card) (sq_nonneg _)
    _=_ := by ring

/-- Actual ordered-offset averaging; every window and source charge remains explicit. -/
theorem sampledDefectSum_normalized_H5_le {r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) :
    sampledDefectSum (r : ℝ) H A g (symmetricWindow M r)/(r : ℝ)^3≤
      12*(2*(M : ℝ)+3)^3*
        (((∑j∈Finset.range (Nat.log2 (2*M*r)+1),
          2^j*localSourceRunCharge A g hg
            (orbitEndpointRegion (leftWordBall (1 : Point 2) (14*(H+4)*r)) g
              (symmetricTagWindow M r)) j) : ℕ) : ℝ)/(r : ℝ)^6 := by
  let P := leftWordBall (1 : Point 2) (14*(H+4)*r)
  let W : ℝ :=
    (((∑j∈Finset.range (Nat.log2 (2*M*r)+1),
      2^j*localSourceRunCharge A g hg (orbitEndpointRegion P g (symmetricTagWindow M r)) j) : ℕ) : ℝ)
  have hW : 0≤W := Nat.cast_nonneg _
  have hrR : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have huv : -((M*r : ℕ) : ℤ)≤((M*r : ℕ) : ℤ) := by omega
  have hbase :
      sampledDefectSum (r : ℝ) H A g (symmetricWindow M r)≤
        12*((symmetricWindow M r).card : ℝ)^2*((symmetricTagWindow M r).card : ℝ)*W/
          (r : ℝ)^6 := by
    have h := sampledDefectSum_H5_le_sourceCharges hr H A g hg
      (-((M*r : ℕ) : ℤ)) ((M*r : ℕ) : ℤ) huv
    rw [symmetricWindow_width M r] at h
    exact h
  have hprod := symmetricWindow_card_product_bound hr M
  have hnum :
      12*((symmetricWindow M r).card : ℝ)^2*((symmetricTagWindow M r).card : ℝ)*W≤
        12*((2*(M : ℝ)+3)^3*(r : ℝ)^3)*W := by
    calc
      _=12*(((symmetricWindow M r).card : ℝ)^2*
          ((symmetricTagWindow M r).card : ℝ))*W := by ring
      _≤_ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (by norm_num)) hW
  change sampledDefectSum (r : ℝ) H A g (symmetricWindow M r)/(r : ℝ)^3≤
    12*(2*(M : ℝ)+3)^3*W/(r : ℝ)^6
  calc
    _≤(12*((symmetricWindow M r).card : ℝ)^2*((symmetricTagWindow M r).card : ℝ)*W/
        (r : ℝ)^6)/(r : ℝ)^3 :=
      div_le_div_of_nonneg_right hbase (pow_nonneg hrR.le 3)
    _≤(12*((2*(M : ℝ)+3)^3*(r : ℝ)^3)*W/(r : ℝ)^6)/(r : ℝ)^3 :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hnum (pow_nonneg hrR.le 6)) (pow_nonneg hrR.le 3)
    _=_ := by
      field_simp [hrR.ne'] <;> ring

end
end RicciVerification.L1SampledBadTriplesAverage

#print axioms RicciVerification.L1SampledBadTriplesAverage.orderedOffsets
#print axioms RicciVerification.L1SampledBadTriplesAverage.mem_orderedOffsets
#print axioms RicciVerification.L1SampledBadTriplesAverage.cutIndicator_eq_iff
#print axioms RicciVerification.L1SampledBadTriplesAverage.source_slice_badTriple_iff
#print axioms RicciVerification.L1SampledBadTriplesAverage.source_slice_badTriples_card
#print axioms RicciVerification.L1SampledBadTriplesAverage.sum_badTriples_eq_sum_badStarts
#print axioms RicciVerification.L1SampledBadTriplesAverage.sampledDefectSum
#print axioms RicciVerification.L1SampledBadTriplesAverage.sampledDefectSum_nonneg
#print axioms RicciVerification.L1SampledBadTriplesAverage.sampledDefectSum_le_count
#print axioms RicciVerification.L1SampledBadTriplesAverage.sampledDefectSum_H5_le_count
#print axioms RicciVerification.L1SampledBadTriplesAverage.sampledDefectSum_H5_le_sourceCharges
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricWindow
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricTagWindow
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricWindow_card
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricTagWindow_card
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricWindow_width
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricWindow_card_bounds
#print axioms RicciVerification.L1SampledBadTriplesAverage.symmetricWindow_card_product_bound
#print axioms RicciVerification.L1SampledBadTriplesAverage.sampledDefectSum_normalized_H5_le