module

public import RicciVerification.HeisenbergCoarseFilledGeometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Finite-product measure bound for the actual coarse-cell boundary layer.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate tiles, dilation, membership and
continuum planning, and is excluded from independent complete-body reviews
of this implementation. The author ran no Lean, SSH, native checks, logs
or Comparator.

Canonical finite-Pi and product Lebesgue measures, interval volume and outer
measure subadditivity retain Johannes Holzl's, Mario Carneiro's, Floris van
Doorn's, Sebastien Gouezel's, Yury Kudryashov's and the original pinned
Mathlib contributors' Apache2 attribution. The membership/containment
supplier retains the actual nonsymmetric LEFT source multiplication.

For every m >= 0 and positive natural k, the actual filled finite coarse
cell differs from the actual anisotropic dilate of the real half-open box
by coordinate volume at most 2*m*k^(2m+1); for H5 this is 4*k^5.
The proof uses two product slabs and subadditivity, with no assertion that
the slabs are disjoint and no Fubini theorem for the shear function.
No topology/measure instance on the algebraic HeisenbergPoint type,
CC identification, coherent nesting, compactness, halfspace classification
or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators symmDiff ENNReal

namespace RicciVerification.HeisenbergCoarseFilling
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation HeisenbergFilledCuts

theorem measurableSet_vectorBox (m k : ℕ) :
    MeasurableSet (vectorBox m k) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem vectorBox_volume (m k : ℕ) :
    (volume : Measure (CoordinateVector m)) (vectorBox m k)=(k : ℝ≥0∞)^m := by
  unfold vectorBox
  rw [volume_pi_pi]
  simp only [Real.volume_Ico,sub_zero,ENNReal.ofReal_natCast,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem measurableSet_horizontalBox (m k : ℕ) :
    MeasurableSet (horizontalBox m k) := by
  exact (measurableSet_vectorBox m k).prod (measurableSet_vectorBox m k)

theorem horizontalBox_volume (m k : ℕ) :
    (volume : Measure (HorizontalSpace m)) (horizontalBox m k)=
      (k : ℝ≥0∞)^(2*m) := by
  rw [horizontalBox,Measure.volume_eq_prod,Measure.prod_prod,
    vectorBox_volume,←pow_add]
  congr 1
  omega

theorem boundarySlabs_lower_volume (m k : ℕ) :
    (volume : Measure (CoordinateSpace m))
        (horizontalBox m k ×ˢ Ico (0 : ℝ) ((m : ℝ)*(k : ℝ)))=
      (m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1) := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,horizontalBox_volume,Real.volume_Ico]
  simp only [sub_zero,ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ENNReal.ofReal_natCast]
  rw [pow_succ]
  ring

theorem boundarySlabs_upper_volume (m k : ℕ) :
    (volume : Measure (CoordinateSpace m))
        (horizontalBox m k ×ˢ
          Ico ((k : ℝ)^2) ((k : ℝ)^2+(m : ℝ)*(k : ℝ)))=
      (m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1) := by
  have he : (k : ℝ)^2+(m : ℝ)*(k : ℝ)-(k : ℝ)^2=
      (m : ℝ)*(k : ℝ) := by ring
  rw [Measure.volume_eq_prod,Measure.prod_prod,horizontalBox_volume,Real.volume_Ico]
  simp only [he,ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ENNReal.ofReal_natCast]
  rw [pow_succ]
  ring

theorem measurableSet_boundarySlabs (m k : ℕ) :
    MeasurableSet (boundarySlabs m k) := by
  exact ((measurableSet_horizontalBox m k).prod measurableSet_Ico).union
    ((measurableSet_horizontalBox m k).prod measurableSet_Ico)

/-- This is subadditivity, including when the two slabs overlap. -/
theorem boundarySlabs_volume_le (m k : ℕ) :
    (volume : Measure (CoordinateSpace m)) (boundarySlabs m k)≤
      2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1) := by
  unfold boundarySlabs
  calc
    _≤(volume : Measure (CoordinateSpace m))
          (horizontalBox m k ×ˢ Ico (0 : ℝ) ((m : ℝ)*(k : ℝ)))+
        (volume : Measure (CoordinateSpace m))
          (horizontalBox m k ×ˢ
            Ico ((k : ℝ)^2) ((k : ℝ)^2+(m : ℝ)*(k : ℝ))) :=
      measure_union_le _ _
    _=2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1) := by
      rw [boundarySlabs_lower_volume,boundarySlabs_upper_volume]
      ring

theorem filledCoarseCell_volume (m k : ℕ) :
    (volume : Measure (CoordinateSpace m)) (filledCoarseCell m k)=
      (k : ℝ≥0∞)^(2*m+2) := by
  rw [filledCoarseCell,filledCut_volume,Lattice.coarseRepresentatives_card,Nat.cast_pow]

theorem dilatedUnitBox_volume (m k : ℕ) :
    (volume : Measure (CoordinateSpace m)) (dilatedUnitBox m k)=
      (k : ℝ≥0∞)^(2*m+2) := by
  rw [dilatedUnitBox,coordinateDilation_unitBox_volume,
    abs_of_nonneg (Nat.cast_nonneg k),ENNReal.ofReal_natCast]

/-- A uniform explicit bound, with no source regularity or profile assumption. -/
theorem filledCoarseCell_symmDiff_volume_le {m k : ℕ} (hk : 1≤k) :
    (volume : Measure (CoordinateSpace m))
        (filledCoarseCell m k ∆ dilatedUnitBox m k)≤
      2*(m : ℝ≥0∞)*(k : ℝ≥0∞)^(2*m+1) :=
  (measure_mono (filledCoarseCell_symmDiff_subset_boundarySlabs hk)).trans
    (boundarySlabs_volume_le m k)

theorem filledCoarseCell_H5_symmDiff_volume_le {k : ℕ} (hk : 1≤k) :
    (volume : Measure (CoordinateSpace 2))
        (filledCoarseCell 2 k ∆ dilatedUnitBox 2 k)≤
      4*(k : ℝ≥0∞)^5 := by
  have h := filledCoarseCell_symmDiff_volume_le (m:=2) hk
  norm_num at h ⊢
  exact h

end
end RicciVerification.HeisenbergCoarseFilling

#print axioms RicciVerification.HeisenbergCoarseFilling.measurableSet_vectorBox
#print axioms RicciVerification.HeisenbergCoarseFilling.vectorBox_volume
#print axioms RicciVerification.HeisenbergCoarseFilling.measurableSet_horizontalBox
#print axioms RicciVerification.HeisenbergCoarseFilling.horizontalBox_volume
#print axioms RicciVerification.HeisenbergCoarseFilling.boundarySlabs_lower_volume
#print axioms RicciVerification.HeisenbergCoarseFilling.boundarySlabs_upper_volume
#print axioms RicciVerification.HeisenbergCoarseFilling.measurableSet_boundarySlabs
#print axioms RicciVerification.HeisenbergCoarseFilling.boundarySlabs_volume_le
#print axioms RicciVerification.HeisenbergCoarseFilling.filledCoarseCell_volume
#print axioms RicciVerification.HeisenbergCoarseFilling.dilatedUnitBox_volume
#print axioms RicciVerification.HeisenbergCoarseFilling.filledCoarseCell_symmDiff_volume_le
#print axioms RicciVerification.HeisenbergCoarseFilling.filledCoarseCell_H5_symmDiff_volume_le