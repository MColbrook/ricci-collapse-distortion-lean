module

public import RicciVerification.HeisenbergCoordinateMeasure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Fixed closed boxes in the actual ordinary product-coordinate ambient space.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate measure, tile localization and common-
ambient planning and is excluded from independent complete-body reviews
of this implementation. The author ran no Lean, SSH, native checks, logs
or Comparator.

The horizontal intervals are [-H,H] in every real finite-Pi coordinate.
The central interval is [-H^2,H^2], with the negative lower endpoint written
explicitly as -(H^2). Compactness is finite-Pi/product compactness.
The exact volume is the canonical ordinary product Lebesgue volume.
Canonical Tychonoff/product compactness retains Johannes Holzl's, Mario
Carneiro's, Yury Kudryashov's, Patrick Massot's and the original contributors'
Apache2 attribution. Pi/product/real interval measure retains Floris van
Doorn's, Johannes Holzl's, Sebastien Gouezel's, Yury Kudryashov's and the
original Mathlib contributors' attribution.

All natural ranks m and radii H are included, including m=0 and H=0.
The exact volume is 2^(2m+1)*H^(2m+2), hence 32*H^6 for H5. At radius zero
the box is not declared empty; its actual coordinate volume is zero.
Only the outer typed product measure is rewritten at each product step.
No topology or measure instance is installed on algebraic HeisenbergPoint.
These are compact fixed ambient regions, not compactness of cut families.
No CC identification, true-filled/ideal-cell equality, classification or
Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergCoordinateBoxes
noncomputable section
open HeisenbergCoordinateMeasure

def closedVectorBox (m H : ℕ) : Set (CoordinateVector m) :=
  Set.pi univ (fun _ : Fin m => Icc (-(H : ℝ)) (H : ℝ))

def closedHorizontalBox (m H : ℕ) : Set (HorizontalSpace m) :=
  closedVectorBox m H ×ˢ closedVectorBox m H

def coordinateBox (m H : ℕ) : Set (CoordinateSpace m) :=
  closedHorizontalBox m H ×ˢ Icc (-((H : ℝ)^2)) ((H : ℝ)^2)

theorem mem_closedVectorBox {m H : ℕ} (x : CoordinateVector m) :
    x∈closedVectorBox m H ↔ ∀j : Fin m,|x j|≤(H : ℝ) := by
  simp only [closedVectorBox,Set.mem_pi,Set.mem_univ,forall_const,
    Set.mem_Icc,←abs_le]

theorem mem_coordinateBox {m H : ℕ} (x : CoordinateSpace m) :
    x∈coordinateBox m H ↔
      (∀j : Fin m,|x.1.1 j|≤(H : ℝ)) ∧
        (∀j : Fin m,|x.1.2 j|≤(H : ℝ)) ∧ |x.2|≤(H : ℝ)^2 := by
  simp only [coordinateBox,closedHorizontalBox,Set.mem_prod,
    mem_closedVectorBox,Set.mem_Icc,←abs_le,and_assoc]

theorem isCompact_closedVectorBox (m H : ℕ) :
    IsCompact (closedVectorBox m H) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem isCompact_closedHorizontalBox (m H : ℕ) :
    IsCompact (closedHorizontalBox m H) :=
  (isCompact_closedVectorBox m H).prod (isCompact_closedVectorBox m H)

theorem isCompact_coordinateBox (m H : ℕ) :
    IsCompact (coordinateBox m H) :=
  (isCompact_closedHorizontalBox m H).prod isCompact_Icc

theorem isClosed_coordinateBox (m H : ℕ) :
    IsClosed (coordinateBox m H) :=
  (isCompact_coordinateBox m H).isClosed

theorem measurableSet_closedVectorBox (m H : ℕ) :
    MeasurableSet (closedVectorBox m H) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem measurableSet_closedHorizontalBox (m H : ℕ) :
    MeasurableSet (closedHorizontalBox m H) :=
  (measurableSet_closedVectorBox m H).prod (measurableSet_closedVectorBox m H)

theorem measurableSet_coordinateBox (m H : ℕ) :
    MeasurableSet (coordinateBox m H) :=
  (measurableSet_closedHorizontalBox m H).prod measurableSet_Icc

theorem closedVectorBox_volume (m H : ℕ) :
    (volume : Measure (CoordinateVector m)) (closedVectorBox m H)=
      (2*(H : ℝ≥0∞))^m := by
  have hlen : (H : ℝ)-(-(H : ℝ))=2*(H : ℝ) := by ring
  unfold closedVectorBox
  rw [volume_pi_pi]
  simp only [Real.volume_Icc,hlen,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),ENNReal.ofReal_natCast,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  norm_num

theorem closedHorizontalBox_volume (m H : ℕ) :
    (volume : Measure (HorizontalSpace m)) (closedHorizontalBox m H)=
      (2*(H : ℝ≥0∞))^(2*m) := by
  rw [closedHorizontalBox,
    Measure.volume_eq_prod (CoordinateVector m) (CoordinateVector m),Measure.prod_prod]
  simp only [closedVectorBox_volume]
  rw [←pow_add]
  congr 1
  omega

theorem closedCentralInterval_volume (H : ℕ) :
    (volume : Measure ℝ) (Icc (-((H : ℝ)^2)) ((H : ℝ)^2))=
      2*(H : ℝ≥0∞)^2 := by
  have hlen : (H : ℝ)^2-(-((H : ℝ)^2))=2*(H : ℝ)^2 := by ring
  rw [Real.volume_Icc,hlen]
  simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),
    ENNReal.ofReal_pow (Nat.cast_nonneg H),ENNReal.ofReal_natCast]
  norm_num

theorem coordinateBox_volume (m H : ℕ) :
    (volume : Measure (CoordinateSpace m)) (coordinateBox m H)=
      (2 : ℝ≥0∞)^(2*m+1)*(H : ℝ≥0∞)^(2*m+2) := by
  rw [coordinateBox,Measure.volume_eq_prod (HorizontalSpace m) ℝ,Measure.prod_prod,
    closedHorizontalBox_volume,closedCentralInterval_volume]
  calc
    (2*(H : ℝ≥0∞))^(2*m)*(2*(H : ℝ≥0∞)^2)=
        (2 : ℝ≥0∞)^(2*m)*(H : ℝ≥0∞)^(2*m)*(2*(H : ℝ≥0∞)^2) := by
      rw [mul_pow]
    _=(2 : ℝ≥0∞)^(2*m+1)*(H : ℝ≥0∞)^(2*m+2) := by
      rw [pow_add,pow_add,pow_one]
      ring

theorem coordinateBox_H5_volume (H : ℕ) :
    (volume : Measure (CoordinateSpace 2)) (coordinateBox 2 H)=
      32*(H : ℝ≥0∞)^6 := by
  have h := coordinateBox_volume 2 H
  norm_num at h ⊢
  exact h

theorem coordinateBox_volume_ne_top (m H : ℕ) :
    (volume : Measure (CoordinateSpace m)) (coordinateBox m H)≠∞ := by
  rw [coordinateBox_volume]
  exact ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top 2))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top H))

theorem coordinateBox_volume_lt_top (m H : ℕ) :
    (volume : Measure (CoordinateSpace m)) (coordinateBox m H)<∞ :=
  lt_top_iff_ne_top.mpr (coordinateBox_volume_ne_top m H)

theorem coordinateBox_zero_volume (m : ℕ) :
    (volume : Measure (CoordinateSpace m)) (coordinateBox m 0)=0 := by
  rw [coordinateBox_volume]
  have hpower : 2*m+2≠0 := by omega
  simp only [Nat.cast_zero,zero_pow hpower,mul_zero]

end
end RicciVerification.HeisenbergCoordinateBoxes

#print axioms RicciVerification.HeisenbergCoordinateBoxes.closedVectorBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.closedHorizontalBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.mem_closedVectorBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.mem_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.isCompact_closedVectorBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.isCompact_closedHorizontalBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.isCompact_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.isClosed_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.measurableSet_closedVectorBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.measurableSet_closedHorizontalBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.measurableSet_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxes.closedVectorBox_volume
#print axioms RicciVerification.HeisenbergCoordinateBoxes.closedHorizontalBox_volume
#print axioms RicciVerification.HeisenbergCoordinateBoxes.closedCentralInterval_volume
#print axioms RicciVerification.HeisenbergCoordinateBoxes.coordinateBox_volume
#print axioms RicciVerification.HeisenbergCoordinateBoxes.coordinateBox_H5_volume
#print axioms RicciVerification.HeisenbergCoordinateBoxes.coordinateBox_volume_ne_top
#print axioms RicciVerification.HeisenbergCoordinateBoxes.coordinateBox_volume_lt_top
#print axioms RicciVerification.HeisenbergCoordinateBoxes.coordinateBox_zero_volume