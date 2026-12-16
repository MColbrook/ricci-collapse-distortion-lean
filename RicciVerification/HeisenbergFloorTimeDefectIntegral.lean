module

public import RicciVerification.HeisenbergBalancedFlowApproximation
public import RicciVerification.L1SampledBadTriplesAverage
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual floor-time integrals are bounded by the finite ordered-offset sum.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream floor-time research, exact balanced powers,
finite sampled defects and endpoint-counting planning, and is excluded
from independent complete-body reviews of this implementation. The
author ran no Lean, SSH, native checks, logs or Comparator.

Time triples are EXACTLY the ordinary product R x (R x R), with its
canonical product volume. The open time domain is
-M<t0<t1<t2<M. The actual floor cell for exponent n is
Ico(2*n/r,2*(n+1)/r), of length 2/r for r>0, and its triple product
has volume 8/r^3. Signed integer offsets are retained.

At positive natural r, every time-domain point has all three actual
floor indices in symmetricWindow M r, and those indices are
nondecreasing. If two consecutive indices coincide, the actual sampled
triangle defect is EXACTLY zero. The remaining triples are strictly
ordered. This yields a pointwise finite indicator representation of
the domain-masked spatial defect integral. Each term has a measurable
finite-volume cell, proving actual integrability on the time domain.
No joint space-time Fubini theorem or preexisting measurability of a
parameter integral is assumed.

Integrating the finite representation gives a sum of actual cell
intersection volumes times the actual spatial defect coefficients.
Their nonnegativity gives the factor 8/r^3. The owned normalized H5
source-charge estimate then yields the explicit coefficient
96*(2*M+3)^3, with the actual dyadic scale range and actual expanded
endpoint region unchanged. All natural H,M, including zero, are
included; r>=1 is retained. The final source-charge application
retains nonzero horizontal projection of g. The analytic cell estimate
does not require that extra condition.

This is an upper bound, not a smallness, vanishing, NM-identification,
classification or Naor--Young conclusion. No global raw-point topology
or measure instances are installed. The balanced-power, finite-count
and spatial-integral suppliers retain their separately recorded
primary/draft provenance. Canonical floor proofs retain Mario
Carneiro's and Kevin Kappelmann's Apache2 attribution; product measure
retains Floris van Doorn's attribution; real Lebesgue volume and Bochner
indicator/finite-sum integration retain Johannes Holzl's, Zhouhang
Zhou's, Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's and the
original pinned Lean/Mathlib contributors' attribution. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergFloorTimeDefectIntegral
noncomputable section
open Lattice L1Perimeter TriangleDefectStability
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergLatticeSamplingLimit HeisenbergBalancedFlowApproximation
open L1SampledBadTriplesAverage

abbrev TimeTriple := ℝ×(ℝ×ℝ)

def floorTimeCell (r : ℝ) (n : ℤ) : Set ℝ :=
  Ico (2*(n : ℝ)/r) (2*((n : ℝ)+1)/r)

theorem mem_floorTimeCell_iff {r : ℝ} (hr : 0<r) (n : ℤ) (t : ℝ) :
    t∈floorTimeCell r n ↔ floorCoord r t=n := by
  change (2*(n : ℝ)/r≤t ∧ t<2*((n : ℝ)+1)/r) ↔ Int.floor (r*t/2)=n
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨hlo,hhi⟩
    have hlo' := (div_le_iff₀ hr).mp hlo
    have hhi' := (lt_div_iff₀ hr).mp hhi
    constructor <;> nlinarith only [hlo',hhi']
  · rintro ⟨hlo,hhi⟩
    constructor
    · apply (div_le_iff₀ hr).mpr
      nlinarith only [hlo]
    · apply (lt_div_iff₀ hr).mpr
      nlinarith only [hhi]

theorem measurableSet_floorTimeCell (r : ℝ) (n : ℤ) :
    MeasurableSet (floorTimeCell r n) :=
  measurableSet_Ico

theorem floorTimeCell_volume {r : ℝ} (hr : 0<r) (n : ℤ) :
    (volume : Measure ℝ) (floorTimeCell r n)=ENNReal.ofReal (2/r) := by
  rw [floorTimeCell,Real.volume_Ico]
  congr 1
  ring

theorem floorTimeCell_length {r : ℝ} (hr : 0<r) (n : ℤ) :
    (volume : Measure ℝ).real (floorTimeCell r n)=2/r := by
  rw [measureReal_def,floorTimeCell_volume hr,ENNReal.toReal_ofReal (by positivity)]

def floorTimeIndex (r : ℝ) (t : TimeTriple) : ℤ×(ℤ×ℤ) :=
  (floorCoord r t.1,(floorCoord r t.2.1,floorCoord r t.2.2))

def floorTimeCell3 (r : ℝ) (n : ℤ×(ℤ×ℤ)) : Set TimeTriple :=
  floorTimeCell r n.1 ×ˢ (floorTimeCell r n.2.1 ×ˢ floorTimeCell r n.2.2)

theorem mem_floorTimeCell3_iff {r : ℝ} (hr : 0<r)
    (n : ℤ×(ℤ×ℤ)) (t : TimeTriple) :
    t∈floorTimeCell3 r n ↔ floorTimeIndex r t=n := by
  change (t.1∈floorTimeCell r n.1 ∧ t.2.1∈floorTimeCell r n.2.1 ∧
    t.2.2∈floorTimeCell r n.2.2) ↔ _
  rw [mem_floorTimeCell_iff hr,mem_floorTimeCell_iff hr,mem_floorTimeCell_iff hr]
  constructor
  · rintro ⟨h0,h1,h2⟩
    exact Prod.ext h0 (Prod.ext h1 h2)
  · intro h
    exact ⟨congrArg (fun q : ℤ×(ℤ×ℤ) => q.1) h,
      congrArg (fun q : ℤ×(ℤ×ℤ) => q.2.1) h,
      congrArg (fun q : ℤ×(ℤ×ℤ) => q.2.2) h⟩

theorem measurableSet_floorTimeCell3 (r : ℝ) (n : ℤ×(ℤ×ℤ)) :
    MeasurableSet (floorTimeCell3 r n) :=
  (measurableSet_floorTimeCell r n.1).prod
    ((measurableSet_floorTimeCell r n.2.1).prod (measurableSet_floorTimeCell r n.2.2))

theorem floorTimeCell3_volume {r : ℝ} (hr : 0<r) (n : ℤ×(ℤ×ℤ)) :
    (volume : Measure TimeTriple) (floorTimeCell3 r n)=ENNReal.ofReal (8/r^3) := by
  rw [floorTimeCell3,Measure.volume_eq_prod ℝ (ℝ×ℝ),Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
  simp only [floorTimeCell_volume hr]
  calc
    _=(ENNReal.ofReal (2/r))^3 := by
      simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc]
    _=ENNReal.ofReal ((2/r)^3) := (ENNReal.ofReal_pow (by positivity : 0≤2/r) 3).symm
    _=ENNReal.ofReal (8/r^3) := by congr 1; ring

theorem floorTimeCell3_volume_ne_top {r : ℝ} (hr : 0<r) (n : ℤ×(ℤ×ℤ)) :
    (volume : Measure TimeTriple) (floorTimeCell3 r n)≠∞ := by
  rw [floorTimeCell3_volume hr]
  exact ENNReal.ofReal_ne_top

theorem floorTimeCell3_real_volume {r : ℝ} (hr : 0<r) (n : ℤ×(ℤ×ℤ)) :
    (volume : Measure TimeTriple).real (floorTimeCell3 r n)=8/r^3 := by
  rw [measureReal_def,floorTimeCell3_volume hr,ENNReal.toReal_ofReal (by positivity)]

def timeDomain (M : ℕ) : Set TimeTriple :=
  {t | -(M : ℝ)<t.1 ∧ t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.2.2<(M : ℝ)}

theorem measurableSet_timeDomain (M : ℕ) :
    MeasurableSet (timeDomain M) := by
  have hopen : IsOpen (timeDomain M) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd)
          (continuous_snd.comp continuous_snd)).inter
          (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)))
  exact hopen.measurableSet

theorem timeDomain_coordinate_bounds (M : ℕ) (t : TimeTriple) (ht : t∈timeDomain M) :
    t.1∈Icc (-(M : ℝ)) (M : ℝ) ∧
      t.2.1∈Icc (-(M : ℝ)) (M : ℝ) ∧
      t.2.2∈Icc (-(M : ℝ)) (M : ℝ) := by
  change -(M : ℝ)<t.1 ∧ t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.2.2<(M : ℝ) at ht
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]

theorem timeDomain_volume_ne_top (M : ℕ) :
    (volume : Measure TimeTriple) (timeDomain M)≠∞ := by
  let I : Set ℝ := Icc (-(M : ℝ)) (M : ℝ)
  have hs : timeDomain M⊆I ×ˢ (I ×ˢ I) := by
    intro t ht
    exact timeDomain_coordinate_bounds M t ht
  have hf : (volume : Measure TimeTriple) (I ×ˢ (I ×ˢ I))≠∞ := by
    rw [Measure.volume_eq_prod ℝ (ℝ×ℝ),Measure.prod_prod,
      Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
    dsimp only [I]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  exact ne_top_of_le_ne_top hf (measure_mono hs)

theorem floorCoord_mem_symmetricWindow (r M : ℕ) (t : ℝ)
    (ht : t∈Icc (-(M : ℝ)) (M : ℝ)) :
    floorCoord (r : ℝ) t∈symmetricWindow M r := by
  have hlo := mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg r : (0 : ℝ)≤r)
  have hhi := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg r : (0 : ℝ)≤r)
  have hprod : (0 : ℝ)≤(r : ℝ)*(M : ℝ) :=
    mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg M)
  change Int.floor ((r : ℝ)*t/2)∈
    Finset.Icc (-((M*r : ℕ) : ℤ)) ((M*r : ℕ) : ℤ)
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.le_floor.mpr
    push_cast
    nlinarith only [hlo,hprod]
  · apply Int.floor_le_iff.mpr
    push_cast
    nlinarith only [hhi,hprod]

theorem floorTimeIndex_mem_window (r M : ℕ) (t : TimeTriple)
    (ht : t∈timeDomain M) :
    floorTimeIndex (r : ℝ) t∈
      (symmetricWindow M r).product ((symmetricWindow M r).product (symmetricWindow M r)) := by
  have hc := timeDomain_coordinate_bounds M t ht
  apply Finset.mem_product.mpr
  refine ⟨floorCoord_mem_symmetricWindow r M t.1 hc.1,?_⟩
  exact Finset.mem_product.mpr
    ⟨floorCoord_mem_symmetricWindow r M t.2.1 hc.2.1,
      floorCoord_mem_symmetricWindow r M t.2.2 hc.2.2⟩

theorem floorTimeIndex_nondecreasing (r M : ℕ) (t : TimeTriple)
    (ht : t∈timeDomain M) :
    (floorTimeIndex (r : ℝ) t).1≤(floorTimeIndex (r : ℝ) t).2.1 ∧
      (floorTimeIndex (r : ℝ) t).2.1≤(floorTimeIndex (r : ℝ) t).2.2 := by
  have h01 : t.1≤t.2.1 := ht.2.1.le
  have h12 : t.2.1≤t.2.2 := ht.2.2.1.le
  change Int.floor ((r : ℝ)*t.1/2)≤Int.floor ((r : ℝ)*t.2.1/2) ∧
    Int.floor ((r : ℝ)*t.2.1/2)≤Int.floor ((r : ℝ)*t.2.2/2)
  exact ⟨Int.floor_le_floor
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h01 (Nat.cast_nonneg r)) (by norm_num)),
    Int.floor_le_floor
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg r)) (by norm_num))⟩

def offsetDefectIntegral {m : ℕ} (r : ℝ) (H : ℕ) (A : Finset (Point m))
    (g : Point m) (n : ℤ×(ℤ×ℤ)) : ℝ :=
  ∫x in coordinateBox m H,triangleDefect
    (latticeSample r (g^n.1) A x)
    (latticeSample r (g^n.2.1) A x)
    (latticeSample r (g^n.2.2) A x) ∂volume

theorem offsetDefectIntegral_nonneg {m : ℕ} (r : ℝ) (H : ℕ)
    (A : Finset (Point m)) (g : Point m) (n : ℤ×(ℤ×ℤ)) :
    0≤offsetDefectIntegral r H A g n :=
  integral_nonneg (fun x => triangleDefect_nonneg _ _ _)

theorem offsetDefectIntegral_zero_of_tie {m : ℕ} (r : ℝ) (H : ℕ)
    (A : Finset (Point m)) (g : Point m) (n : ℤ×(ℤ×ℤ))
    (hn : n.1=n.2.1 ∨ n.2.1=n.2.2) :
    offsetDefectIntegral r H A g n=0 := by
  rcases hn with h | h <;> simp [offsetDefectIntegral,h,triangleDefect]

def floorTimeDefect {m : ℕ} (r : ℝ) (H : ℕ) (A : Finset (Point m))
    (g : Point m) (t : TimeTriple) : ℝ :=
  offsetDefectIntegral r H A g (floorTimeIndex r t)

theorem floorTimeDefect_apply {m : ℕ} (r : ℝ) (H : ℕ)
    (A : Finset (Point m)) (g : Point m) (t : TimeTriple) :
    floorTimeDefect r H A g t=
      ∫x in coordinateBox m H,triangleDefect
        (latticeSample r (g^(floorCoord r t.1)) A x)
        (latticeSample r (g^(floorCoord r t.2.1)) A x)
        (latticeSample r (g^(floorCoord r t.2.2)) A x) ∂volume := rfl

theorem floorTimeDefect_indicator_eq_sum {m r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point m)) (g : Point m) :
    (timeDomain M).indicator (floorTimeDefect (r : ℝ) H A g)=
      fun t : TimeTriple => ∑n∈orderedOffsets (symmetricWindow M r),
        (timeDomain M∩floorTimeCell3 (r : ℝ) n).indicator
          (fun _ : TimeTriple => offsetDefectIntegral (r : ℝ) H A g n) t := by
  classical
  have hrR : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  funext t
  by_cases ht : t∈timeDomain M
  · rw [Set.indicator_of_mem ht]
    let n := floorTimeIndex (r : ℝ) t
    have hwin := floorTimeIndex_mem_window r M t ht
    have hnd := floorTimeIndex_nondecreasing r M t ht
    by_cases hord : n.1<n.2.1 ∧ n.2.1<n.2.2
    · have hn : n∈orderedOffsets (symmetricWindow M r) :=
        (mem_orderedOffsets _ n).mpr ⟨hwin,hord⟩
      have hself : t∈timeDomain M∩floorTimeCell3 (r : ℝ) n :=
        ⟨ht,(mem_floorTimeCell3_iff hrR n t).mpr rfl⟩
      symm
      calc
        _=(timeDomain M∩floorTimeCell3 (r : ℝ) n).indicator
            (fun _ : TimeTriple => offsetDefectIntegral (r : ℝ) H A g n) t := by
          apply Finset.sum_eq_single n
          · intro k _hk hkn
            have hnot : t∉timeDomain M∩floorTimeCell3 (r : ℝ) k := by
              intro htk
              have he : n=k := (mem_floorTimeCell3_iff hrR k t).mp htk.2
              exact hkn he.symm
            exact Set.indicator_of_notMem hnot _
          · intro hnnot
            exact (hnnot hn).elim
        _=offsetDefectIntegral (r : ℝ) H A g n := Set.indicator_of_mem hself _
        _=_ := rfl
    · have heq : n.1=n.2.1 ∨ n.2.1=n.2.2 := by
        change n.1≤n.2.1 ∧ n.2.1≤n.2.2 at hnd
        omega
      have hz : floorTimeDefect (r : ℝ) H A g t=0 :=
        offsetDefectIntegral_zero_of_tie (r : ℝ) H A g n heq
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hnot : t∉timeDomain M∩floorTimeCell3 (r : ℝ) k := by
        intro htk
        have he : n=k := (mem_floorTimeCell3_iff hrR k t).mp htk.2
        apply hord
        rw [he]
        exact ((mem_orderedOffsets _ k).mp hk).2
      exact Set.indicator_of_notMem hnot _
  · rw [Set.indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro n _hn
    have hnot : t∉timeDomain M∩floorTimeCell3 (r : ℝ) n := by
      intro h
      exact ht h.1
    exact Set.indicator_of_notMem hnot _

theorem integrable_floorTimeCellTerm {m r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point m)) (g : Point m) (n : ℤ×(ℤ×ℤ)) :
    Integrable
      ((timeDomain M∩floorTimeCell3 (r : ℝ) n).indicator
        (fun _ : TimeTriple => offsetDefectIntegral (r : ℝ) H A g n))
      (volume : Measure TimeTriple) := by
  have hrR : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hf : (volume : Measure TimeTriple)
      (timeDomain M∩floorTimeCell3 (r : ℝ) n)≠∞ :=
    ne_top_of_le_ne_top (floorTimeCell3_volume_ne_top hrR n) (measure_mono inter_subset_right)
  have hc :
      IntegrableOn (fun _ : TimeTriple => offsetDefectIntegral (r : ℝ) H A g n)
        (timeDomain M∩floorTimeCell3 (r : ℝ) n) (volume : Measure TimeTriple) :=
    integrableOn_const hf
  exact hc.integrable_indicator
    ((measurableSet_timeDomain M).inter (measurableSet_floorTimeCell3 (r : ℝ) n))

theorem integrableOn_floorTimeDefect {m r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point m)) (g : Point m) :
    IntegrableOn (floorTimeDefect (r : ℝ) H A g) (timeDomain M)
      (volume : Measure TimeTriple) := by
  apply (integrable_indicator_iff (measurableSet_timeDomain M)).mp
  rw [floorTimeDefect_indicator_eq_sum hr]
  exact integrable_finsetSum (orderedOffsets (symmetricWindow M r))
    (fun n _hn => integrable_floorTimeCellTerm hr H M A g n)

theorem integral_floorTimeDefect_eq_sum {m r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point m)) (g : Point m) :
    (∫t in timeDomain M,floorTimeDefect (r : ℝ) H A g t ∂volume)=
      ∑n∈orderedOffsets (symmetricWindow M r),
        (volume : Measure TimeTriple).real (timeDomain M∩floorTimeCell3 (r : ℝ) n)*
          offsetDefectIntegral (r : ℝ) H A g n := by
  calc
    _=(∫t : TimeTriple,(timeDomain M).indicator (floorTimeDefect (r : ℝ) H A g) t ∂volume) :=
      (integral_indicator (measurableSet_timeDomain M)).symm
    _=(∫t : TimeTriple,∑n∈orderedOffsets (symmetricWindow M r),
        (timeDomain M∩floorTimeCell3 (r : ℝ) n).indicator
          (fun _ : TimeTriple => offsetDefectIntegral (r : ℝ) H A g n) t ∂volume) := by
      rw [floorTimeDefect_indicator_eq_sum hr]
    _=∑n∈orderedOffsets (symmetricWindow M r),
        ∫t : TimeTriple,(timeDomain M∩floorTimeCell3 (r : ℝ) n).indicator
          (fun _ : TimeTriple => offsetDefectIntegral (r : ℝ) H A g n) t ∂volume :=
      integral_finsetSum _ (fun n _hn => integrable_floorTimeCellTerm hr H M A g n)
    _=_ := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [integral_indicator_const _ ((measurableSet_timeDomain M).inter
        (measurableSet_floorTimeCell3 (r : ℝ) n)),smul_eq_mul]

theorem integral_floorTimeDefect_le {m r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point m)) (g : Point m) :
    (∫t in timeDomain M,floorTimeDefect (r : ℝ) H A g t ∂volume)≤
      (8/(r : ℝ)^3)*sampledDefectSum (r : ℝ) H A g (symmetricWindow M r) := by
  have hrR : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  rw [integral_floorTimeDefect_eq_sum hr]
  calc
    _≤∑n∈orderedOffsets (symmetricWindow M r),
        (8/(r : ℝ)^3)*offsetDefectIntegral (r : ℝ) H A g n := by
      apply Finset.sum_le_sum
      intro n _hn
      have hv :
          (volume : Measure TimeTriple).real (timeDomain M∩floorTimeCell3 (r : ℝ) n)≤
            8/(r : ℝ)^3 := by
        have h := measureReal_mono (μ:=(volume : Measure TimeTriple))
          (show timeDomain M∩floorTimeCell3 (r : ℝ) n⊆floorTimeCell3 (r : ℝ) n
            from inter_subset_right)
          (floorTimeCell3_volume_ne_top hrR n)
        rwa [floorTimeCell3_real_volume hrR n] at h
      exact mul_le_mul_of_nonneg_right hv (offsetDefectIntegral_nonneg _ H A g n)
    _=_ := by
      simp only [sampledDefectSum,Finset.mul_sum,offsetDefectIntegral]

/-- The explicit actual H5 source-charge consequence, with no smallness premise. -/
theorem integral_floorTimeDefect_H5_source_le {r : ℕ} (hr : 1≤r)
    (H M : ℕ) (A : Finset (Point 2)) (g : Point 2) (hg : g.x≠0 ∨ g.y≠0) :
    (∫t in timeDomain M,floorTimeDefect (r : ℝ) H A g t ∂volume)≤
      96*(2*(M : ℝ)+3)^3*
        (((∑j∈Finset.range (Nat.log2 (2*M*r)+1),
          2^j*localSourceRunCharge A g hg
            (orbitEndpointRegion (leftWordBall (1 : Point 2) (14*(H+4)*r)) g
              (symmetricTagWindow M r)) j) : ℕ) : ℝ)/(r : ℝ)^6 := by
  have hcount := sampledDefectSum_normalized_H5_le hr H M A g hg
  calc
    _≤(8/(r : ℝ)^3)*sampledDefectSum (r : ℝ) H A g (symmetricWindow M r) :=
      integral_floorTimeDefect_le hr H M A g
    _=8*(sampledDefectSum (r : ℝ) H A g (symmetricWindow M r)/(r : ℝ)^3) := by ring
    _≤8*(12*(2*(M : ℝ)+3)^3*
        (((∑j∈Finset.range (Nat.log2 (2*M*r)+1),
          2^j*localSourceRunCharge A g hg
            (orbitEndpointRegion (leftWordBall (1 : Point 2) (14*(H+4)*r)) g
              (symmetricTagWindow M r)) j) : ℕ) : ℝ)/(r : ℝ)^6) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    _=_ := by ring

end
end RicciVerification.HeisenbergFloorTimeDefectIntegral

#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.TimeTriple
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.mem_floorTimeCell_iff
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.measurableSet_floorTimeCell
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell_volume
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell_length
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeIndex
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell3
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.mem_floorTimeCell3_iff
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.measurableSet_floorTimeCell3
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell3_volume
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell3_volume_ne_top
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeCell3_real_volume
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.timeDomain
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.measurableSet_timeDomain
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.timeDomain_coordinate_bounds
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.timeDomain_volume_ne_top
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorCoord_mem_symmetricWindow
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeIndex_mem_window
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeIndex_nondecreasing
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.offsetDefectIntegral
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.offsetDefectIntegral_nonneg
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.offsetDefectIntegral_zero_of_tie
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeDefect
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeDefect_apply
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.floorTimeDefect_indicator_eq_sum
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.integrable_floorTimeCellTerm
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.integrableOn_floorTimeDefect
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.integral_floorTimeDefect_eq_sum
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.integral_floorTimeDefect_le
#print axioms RicciVerification.HeisenbergFloorTimeDefectIntegral.integral_floorTimeDefect_H5_source_le