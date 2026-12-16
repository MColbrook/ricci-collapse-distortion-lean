module

public import RicciVerification.HeisenbergTranslatedCoarseBoundary
public import RicciVerification.HeisenbergFiniteTileModels
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Real L1 comparison of actual finite coarse fillings and IDEAL finite tile models.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream actual fillings, translated boundary estimates,
dilation and finite-model planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean, SSH,
native checks, logs or Comparator.

All geometric inputs are the owned packet-59 normalized filling/error and
finite actual-tile model suppliers. No CoarseTileIndex source is imported.
The exact indicator norm identity is proved by the four membership cases.
Its real Bochner integral is the actual symmetric-difference measure's
toReal. Finiteness of actual filling volumes and of the ENNReal error bound
is proved before applying ENNReal.toReal_mono; the real conversion retains
the full positive denominator r^(2m+2). Dilation is not assumed measure-
preserving. Canonical indicator, finite-sum and Bochner APIs retain Zhouhang
Zhou's, Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's and the original
Mathlib contributors' Apache2 attribution. ENNReal and finite-set APIs retain
their original pinned Lean/Mathlib attribution through the owned suppliers.

Every rank, including zero, every finite signed label family Q, natural
k >= 1, real r > 0 and coefficients with absolute value at most one are
included; coefficients may be negative. The actual coarse model and the
ideal finiteTileModel are separate functions, compared by the explicit
error Q.card * 2*m*k^(2m+1)/r^(2m+2), or Q.card * 4*k^5/r^6 for H5.
No raw-point instances, assumed L1 isometry, true/ideal cell equality,
compactness, classification or Naor--Young endpoint is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal symmDiff

namespace RicciVerification.HeisenbergCoarseModelComparison
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTileMeasure HeisenbergFilledCuts
open HeisenbergTranslatedCoarseBoundary HeisenbergTileDilationContinuity
open HeisenbergFiniteTileModels

def coarseBoundaryMass (m k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1))/(ENNReal.ofReal r)^(2*m+2)

theorem coarseBoundaryMass_ne_top (m k : ℕ) {r : ℝ} (hr : 0<r) :
    coarseBoundaryMass m k r≠∞ := by
  apply ENNReal.div_ne_top
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2) (ENNReal.natCast_ne_top m))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k))
  · exact ENNReal.pow_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hr)) _

theorem coarseBoundaryMass_toReal (m k : ℕ) {r : ℝ} (hr : 0<r) :
    (coarseBoundaryMass m k r).toReal=
      (2*(m : ℝ)*(k : ℝ)^(2*m+1))/r^(2*m+2) := by
  simp only [coarseBoundaryMass,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hr.le]

/-- The ACTUAL normalized finite coarse filling at integerDilate k q. -/
def actualCoarseTile {m : ℕ} (r : ℝ) (k : ℕ) (q : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  normalizedTranslatedCoarseFilling r k (Lattice.integerDilate (k : ℤ) q)

theorem measurableSet_actualCoarseTile {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (q : Lattice.Point m) :
    MeasurableSet (actualCoarseTile r k q) := by
  change MeasurableSet
    (scaledFilledCut r ((Lattice.coarseRepresentatives m k).map
      (Equiv.mulLeft (Lattice.integerDilate (k : ℤ) q)).toEmbedding))
  exact measurableSet_scaledFilledCut hr _

theorem actualCoarseTile_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (actualCoarseTile r k q)=
      (k : ℝ≥0∞)^(2*m+2)/(ENNReal.ofReal r)^(2*m+2) := by
  change
    (volume : Measure (CoordinateSpace m))
      (scaledFilledCut r ((Lattice.coarseRepresentatives m k).map
        (Equiv.mulLeft (Lattice.integerDilate (k : ℤ) q)).toEmbedding))=_
  rw [scaledFilledCut_volume hr,Finset.card_map,
    Lattice.coarseRepresentatives_card,Nat.cast_pow]

theorem actualCoarseTile_volume_ne_top {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (actualCoarseTile r k q)≠∞ := by
  rw [actualCoarseTile_volume hr]
  exact ENNReal.div_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k))
    (ENNReal.pow_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hr)) _)

def actualCoarseIndicator {m : ℕ} (r : ℝ) (k : ℕ) (q : Lattice.Point m) :
    CoordinateSpace m→ℝ :=
  (actualCoarseTile r k q).indicator (fun _ : CoordinateSpace m => (1 : ℝ))

theorem measurable_actualCoarseIndicator {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (q : Lattice.Point m) :
    Measurable (actualCoarseIndicator r k q) :=
  measurable_const.indicator (measurableSet_actualCoarseTile hr k q)

theorem integrable_actualCoarseIndicator {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (q : Lattice.Point m) :
    Integrable (actualCoarseIndicator r k q)
      (volume : Measure (CoordinateSpace m)) := by
  have hconst :
      IntegrableOn (fun _ : CoordinateSpace m => (1 : ℝ))
        (actualCoarseTile r k q) (volume : Measure (CoordinateSpace m)) :=
    integrableOn_const (actualCoarseTile_volume_ne_top hr k q)
  exact hconst.integrable_indicator (measurableSet_actualCoarseTile hr k q)

/-- Exact pointwise identity, independent of any measure or finiteness assumptions. -/
theorem norm_sub_indicator_one {X : Type*} (A B : Set X) (x : X) :
    ‖A.indicator (fun _ : X => (1 : ℝ)) x-
      B.indicator (fun _ : X => (1 : ℝ)) x‖=
        (A∆B).indicator (fun _ : X => (1 : ℝ)) x := by
  classical
  by_cases hA : x∈A <;> by_cases hB : x∈B <;>
    simp [Set.mem_symmDiff,hA,hB]

/-- This identity alone makes no integrability assertion for infinite sets.
The comparison below separately proves all required finite volumes. -/
theorem integral_norm_sub_indicator_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫x : X,‖A.indicator (fun _ : X => (1 : ℝ)) x-
      B.indicator (fun _ : X => (1 : ℝ)) x‖ ∂μ)=
        (μ (A∆B)).toReal := by
  calc
    _=(∫x : X,(A∆B).indicator (fun _ : X => (1 : ℝ)) x ∂μ) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => norm_sub_indicator_one A B x))
    _=(μ (A∆B)).toReal := by
      rw [integral_indicator_const (1 : ℝ) (hA.symmDiff hB)]
      change (μ (A∆B)).toReal • (1 : ℝ)=(μ (A∆B)).toReal
      rw [smul_eq_mul,mul_one]

theorem actualCoarseTile_symmDiff_volume_le {m k : ℕ} (hk : 1≤k)
    {r : ℝ} (hr : 0<r) (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m))
      (actualCoarseTile r k q∆dilatedTile ((k : ℝ)/r) q)≤
        coarseBoundaryMass m k r :=
  normalizedCoarseFilling_tile_symmDiff_volume_le hk hr q

theorem integral_norm_actualCoarseIndicator_sub_tileIndicator_le
    {m k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r) (q : Lattice.Point m) :
    (∫x : CoordinateSpace m,
      ‖actualCoarseIndicator r k q x-tileIndicator ((k : ℝ)/r) q x‖ ∂volume)≤
        (2*(m : ℝ)*(k : ℝ)^(2*m+1))/r^(2*m+2) := by
  have hkR : (0 : ℝ)<(k : ℝ) := by exact_mod_cast (show 0<k by omega)
  have hs : 0<(k : ℝ)/r := div_pos hkR hr
  have hA := measurableSet_actualCoarseTile hr k q
  have hB : MeasurableSet (dilatedTile ((k : ℝ)/r) q) :=
    measurableSet_coordinateDilation_image hs.ne' (measurableSet_coordinateUnitTile q)
  have hreal := ENNReal.toReal_mono (coarseBoundaryMass_ne_top m k hr)
    (actualCoarseTile_symmDiff_volume_le hk hr q)
  rw [coarseBoundaryMass_toReal m k hr] at hreal
  change
    (∫x : CoordinateSpace m,
      ‖(actualCoarseTile r k q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x-
        (dilatedTile ((k : ℝ)/r) q).indicator
          (fun _ : CoordinateSpace m => (1 : ℝ)) x‖ ∂volume)≤_
  rw [integral_norm_sub_indicator_one (volume : Measure (CoordinateSpace m))
    (actualCoarseTile r k q) (dilatedTile ((k : ℝ)/r) q) hA hB]
  exact hreal

/-- Actual finite coarse model; the ideal comparison is finiteTileModel Q c (k/r). -/
def actualFiniteCoarseModel {m : ℕ} (Q : Finset (Lattice.Point m)) (c : Q→ℝ)
    (r : ℝ) (k : ℕ) (x : CoordinateSpace m) : ℝ :=
  ∑q : Q,c q*actualCoarseIndicator r k q.val x

theorem measurable_actualFiniteCoarseModel {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    Measurable (actualFiniteCoarseModel Q c r k) := by
  unfold actualFiniteCoarseModel
  exact (Finset.univ : Finset Q).measurable_sum
    (fun q _ => measurable_const.mul (measurable_actualCoarseIndicator hr k q.val))

theorem integrable_actualFiniteCoarseModel {m : ℕ} {r : ℝ} (hr : 0<r)
    (k : ℕ) (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    Integrable (actualFiniteCoarseModel Q c r k)
      (volume : Measure (CoordinateSpace m)) := by
  unfold actualFiniteCoarseModel
  exact integrable_finsetSum (Finset.univ : Finset Q)
    (fun q _ => (integrable_actualCoarseIndicator hr k q.val).const_mul (c q))

theorem actualFiniteCoarseModel_norm_sub_le {m : ℕ}
    (Q : Finset (Lattice.Point m)) (c : Q→ℝ) (r : ℝ) (k : ℕ)
    (x : CoordinateSpace m) :
    ‖actualFiniteCoarseModel Q c r k x-finiteTileModel Q c ((k : ℝ)/r) x‖≤
      ∑q : Q,|c q| * ‖actualCoarseIndicator r k q.val x-
        tileIndicator ((k : ℝ)/r) q.val x‖ := by
  unfold actualFiniteCoarseModel finiteTileModel
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑q : Q,‖c q*actualCoarseIndicator r k q.val x-
      c q*tileIndicator ((k : ℝ)/r) q.val x‖ := norm_sum_le _ _
    _=_ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [←mul_sub,norm_mul,Real.norm_eq_abs]

theorem integral_norm_actualFiniteCoarseModel_sub_le_sum {m k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r)
    (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    (∫x : CoordinateSpace m,
      ‖actualFiniteCoarseModel Q c r k x-finiteTileModel Q c ((k : ℝ)/r) x‖ ∂volume)≤
      ∑q : Q,|c q| * (∫x : CoordinateSpace m,
        ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖ ∂volume) := by
  have hkR : (0 : ℝ)<(k : ℝ) := by exact_mod_cast (show 0<k by omega)
  have hs : 0<(k : ℝ)/r := div_pos hkR hr
  have hleft :
      Integrable
        (fun x : CoordinateSpace m =>
          ‖actualFiniteCoarseModel Q c r k x-finiteTileModel Q c ((k : ℝ)/r) x‖)
        (volume : Measure (CoordinateSpace m)) :=
    ((integrable_actualFiniteCoarseModel hr k Q c).sub
      (integrable_finiteTileModel hs Q c)).norm
  have hi (q : Q) :
      Integrable
        (fun x : CoordinateSpace m => |c q| *
          ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖)
        (volume : Measure (CoordinateSpace m)) :=
    (((integrable_actualCoarseIndicator hr k q.val).sub
      (integrable_tileIndicator hs q.val)).norm).const_mul |c q|
  have hright :
      Integrable
        (fun x : CoordinateSpace m => ∑q : Q,|c q| *
          ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖)
        (volume : Measure (CoordinateSpace m)) :=
    integrable_finsetSum (Finset.univ : Finset Q) (fun q _ => hi q)
  calc
    _≤(∫x : CoordinateSpace m,∑q : Q,|c q| *
        ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖ ∂volume) :=
      integral_mono hleft hright
        (fun x => actualFiniteCoarseModel_norm_sub_le Q c r k x)
    _=_ := by
      rw [integral_finsetSum (Finset.univ : Finset Q) (fun q _ => hi q)]
      simp only [integral_const_mul]

theorem integral_norm_actualFiniteCoarseModel_sub_le {m k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r)
    (Q : Finset (Lattice.Point m)) (c : Q→ℝ) (hc : ∀q : Q,|c q|≤1) :
    (∫x : CoordinateSpace m,
      ‖actualFiniteCoarseModel Q c r k x-finiteTileModel Q c ((k : ℝ)/r) x‖ ∂volume)≤
      (Q.card : ℝ)*((2*(m : ℝ)*(k : ℝ)^(2*m+1))/r^(2*m+2)) := by
  calc
    _≤∑q : Q,|c q| * (∫x : CoordinateSpace m,
        ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖ ∂volume) :=
      integral_norm_actualFiniteCoarseModel_sub_le_sum hk hr Q c
    _≤∑_q : Q,((2*(m : ℝ)*(k : ℝ)^(2*m+1))/r^(2*m+2)) := by
      apply Finset.sum_le_sum
      intro q _
      calc
        _≤1*(∫x : CoordinateSpace m,
            ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖ ∂volume) :=
          mul_le_mul_of_nonneg_right (hc q) (integral_nonneg (fun _ => norm_nonneg _))
        _=(∫x : CoordinateSpace m,
            ‖actualCoarseIndicator r k q.val x-tileIndicator ((k : ℝ)/r) q.val x‖ ∂volume) :=
          one_mul _
        _≤_ := integral_norm_actualCoarseIndicator_sub_tileIndicator_le hk hr q.val
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem integral_norm_actualFiniteCoarseModel_H5_sub_le {k : ℕ}
    (hk : 1≤k) {r : ℝ} (hr : 0<r)
    (Q : Finset (Lattice.Point 2)) (c : Q→ℝ) (hc : ∀q : Q,|c q|≤1) :
    (∫x : CoordinateSpace 2,
      ‖actualFiniteCoarseModel Q c r k x-finiteTileModel Q c ((k : ℝ)/r) x‖ ∂volume)≤
      (Q.card : ℝ)*(4*(k : ℝ)^5/r^6) := by
  have h := integral_norm_actualFiniteCoarseModel_sub_le (m:=2) hk hr Q c hc
  norm_num at h ⊢
  exact h

end
end RicciVerification.HeisenbergCoarseModelComparison

#print axioms RicciVerification.HeisenbergCoarseModelComparison.coarseBoundaryMass
#print axioms RicciVerification.HeisenbergCoarseModelComparison.coarseBoundaryMass_ne_top
#print axioms RicciVerification.HeisenbergCoarseModelComparison.coarseBoundaryMass_toReal
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualCoarseTile
#print axioms RicciVerification.HeisenbergCoarseModelComparison.measurableSet_actualCoarseTile
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualCoarseTile_volume
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualCoarseTile_volume_ne_top
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualCoarseIndicator
#print axioms RicciVerification.HeisenbergCoarseModelComparison.measurable_actualCoarseIndicator
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integrable_actualCoarseIndicator
#print axioms RicciVerification.HeisenbergCoarseModelComparison.norm_sub_indicator_one
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integral_norm_sub_indicator_one
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualCoarseTile_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integral_norm_actualCoarseIndicator_sub_tileIndicator_le
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualFiniteCoarseModel
#print axioms RicciVerification.HeisenbergCoarseModelComparison.measurable_actualFiniteCoarseModel
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integrable_actualFiniteCoarseModel
#print axioms RicciVerification.HeisenbergCoarseModelComparison.actualFiniteCoarseModel_norm_sub_le
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integral_norm_actualFiniteCoarseModel_sub_le_sum
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integral_norm_actualFiniteCoarseModel_sub_le
#print axioms RicciVerification.HeisenbergCoarseModelComparison.integral_norm_actualFiniteCoarseModel_H5_sub_le