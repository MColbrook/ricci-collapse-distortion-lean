module

public import RicciVerification.HeisenbergCoordinateMeasure
public import RicciVerification.HeisenbergCoordinateDilation
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Exact real symmetric-coordinate bridge for the actual nonsymmetric source law.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream source-coordinate and continuum planning and is
excluded from independent complete-body reviews of this implementation.
The author ran no Lean, SSH, native checks, logs or Comparator.

The finite pairing expansion adapts the owned LatticeSymmetricCoordinates
algebra to real coordinates. Canonical finite-sum, ContDiff, Homeomorph and
MeasurableEquiv APIs retain their original Lean/Mathlib authors' Apache2
attribution, including Johannes Holzl, Mario Carneiro, Patrick Massot,
Yury Kudryashov, Sebastien Gouezel and the original contributors.

All ranks m, including zero, and all real dilation parameters are included.
The central coordinate is z0 = z - (sum x_j*y_j)/2. The exact transported
product has central coordinate za+zb+(sum(ax*by-ay*bx))/2.
The chart is a global polynomial homeomorphism with explicit polynomial
inverse on ordinary product coordinates; it is not asserted to be a linear
map, Euclidean isometry or CC metric identification.
No raw HeisenbergPoint topology/measure instance, halfspace classification,
propagation, compactness or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace RicciVerification.HeisenbergSymmetricCoordinates
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation

def horizontalPairing {m : ℕ} (h : HorizontalSpace m) : ℝ :=
  ∑j,h.1 j*h.2 j

def alternatingPairing {m : ℕ} (a b : HorizontalSpace m) : ℝ :=
  ∑j,(a.1 j*b.2 j-a.2 j*b.1 j)

theorem horizontalPairing_add {m : ℕ} (a b : HorizontalSpace m) :
    horizontalPairing (a+b)=horizontalPairing a+horizontalPairing b+
      (∑j,a.1 j*b.2 j)+(∑j,a.2 j*b.1 j) := by
  unfold horizontalPairing
  change (∑j,(a.1 j+b.1 j)*(a.2 j+b.2 j))=
    (∑j,a.1 j*a.2 j)+(∑j,b.1 j*b.2 j)+
      (∑j,a.1 j*b.2 j)+(∑j,a.2 j*b.1 j)
  calc
    _=(∑j,(a.1 j*a.2 j+b.1 j*b.2 j+
        a.1 j*b.2 j+a.2 j*b.1 j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=_ := by simp only [Finset.sum_add_distrib]

theorem horizontalPairing_smul {m : ℕ} (s : ℝ) (h : HorizontalSpace m) :
    horizontalPairing (s • h)=s^2*horizontalPairing h := by
  change (∑j,(s*h.1 j)*(s*h.2 j))=s^2*(∑j,h.1 j*h.2 j)
  exact heisenberg_scaled_pairing s h.1 h.2

theorem alternatingPairing_eq_sub {m : ℕ} (a b : HorizontalSpace m) :
    alternatingPairing a b=(∑j,a.1 j*b.2 j)-(∑j,a.2 j*b.1 j) := by
  simp only [alternatingPairing,Finset.sum_sub_distrib]

theorem alternatingPairing_smul_right {m : ℕ} (t : ℝ)
    (a b : HorizontalSpace m) :
    alternatingPairing a (t • b)=t*alternatingPairing a b := by
  unfold alternatingPairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change a.1 j*(t*b.2 j)-a.2 j*(t*b.1 j)=
    t*(a.1 j*b.2 j-a.2 j*b.1 j)
  ring

def toSymmetric {m : ℕ} (q : CoordinateSpace m) : CoordinateSpace m :=
  (q.1,q.2-horizontalPairing q.1/2)

def fromSymmetric {m : ℕ} (q : CoordinateSpace m) : CoordinateSpace m :=
  (q.1,q.2+horizontalPairing q.1/2)

theorem fromSymmetric_toSymmetric {m : ℕ} (q : CoordinateSpace m) :
    fromSymmetric (toSymmetric q)=q := by
  apply Prod.ext
  · rfl
  · change q.2-horizontalPairing q.1/2+horizontalPairing q.1/2=q.2
    ring

theorem toSymmetric_fromSymmetric {m : ℕ} (q : CoordinateSpace m) :
    toSymmetric (fromSymmetric q)=q := by
  apply Prod.ext
  · rfl
  · change q.2+horizontalPairing q.1/2-horizontalPairing q.1/2=q.2
    ring

def symmetricMul {m : ℕ} (a b : CoordinateSpace m) : CoordinateSpace m :=
  (a.1+b.1,a.2+b.2+alternatingPairing a.1 b.1/2)

/-- Exact BCH product transported from the actual nonsymmetric source multiplication. -/
theorem toSymmetric_mul {m : ℕ} (a b : CoordinateSpace m) :
    toSymmetric (coordinateMul a b)=
      symmetricMul (toSymmetric a) (toSymmetric b) := by
  apply Prod.ext
  · rfl
  · change
      a.2+b.2+(∑j,a.1.1 j*b.1.2 j)-horizontalPairing (a.1+b.1)/2=
        (a.2-horizontalPairing a.1/2)+(b.2-horizontalPairing b.1/2)+
          alternatingPairing a.1 b.1/2
    rw [horizontalPairing_add,alternatingPairing_eq_sub]
    ring

theorem toSymmetric_dilation {m : ℕ} (s : ℝ) (q : CoordinateSpace m) :
    toSymmetric (coordinateDilation s q)=
      coordinateDilation s (toSymmetric q) := by
  apply Prod.ext
  · rfl
  · change s^2*q.2-horizontalPairing (s • q.1)/2=
      s^2*(q.2-horizontalPairing q.1/2)
    rw [horizontalPairing_smul]
    ring

theorem contDiff_toSymmetric (m : ℕ) :
    ContDiff ℝ ⊤ (toSymmetric (m:=m)) := by
  unfold toSymmetric horizontalPairing
  fun_prop

theorem contDiff_fromSymmetric (m : ℕ) :
    ContDiff ℝ ⊤ (fromSymmetric (m:=m)) := by
  unfold fromSymmetric horizontalPairing
  fun_prop

def symmetricCoordinateEquiv (m : ℕ) : CoordinateSpace m ≃ CoordinateSpace m where
  toFun := toSymmetric
  invFun := fromSymmetric
  left_inv := fromSymmetric_toSymmetric
  right_inv := toSymmetric_fromSymmetric

def symmetricCoordinateHomeomorph (m : ℕ) :
    CoordinateSpace m ≃ₜ CoordinateSpace m where
  toEquiv := symmetricCoordinateEquiv m
  continuous_toFun := (contDiff_toSymmetric m).continuous
  continuous_invFun := (contDiff_fromSymmetric m).continuous

def symmetricCoordinateMeasurableEquiv (m : ℕ) :
    CoordinateSpace m ≃ᵐ CoordinateSpace m where
  toEquiv := symmetricCoordinateEquiv m
  measurable_toFun := (contDiff_toSymmetric m).continuous.measurable
  measurable_invFun := (contDiff_fromSymmetric m).continuous.measurable

theorem symmetricCoordinateHomeomorph_apply {m : ℕ} (q : CoordinateSpace m) :
    symmetricCoordinateHomeomorph m q=toSymmetric q := rfl

theorem symmetricCoordinateHomeomorph_symm_apply {m : ℕ} (q : CoordinateSpace m) :
    (symmetricCoordinateHomeomorph m).symm q=fromSymmetric q := rfl

theorem symmetricCoordinateMeasurableEquiv_apply {m : ℕ} (q : CoordinateSpace m) :
    symmetricCoordinateMeasurableEquiv m q=toSymmetric q := rfl

theorem symmetricCoordinateMeasurableEquiv_symm_apply {m : ℕ} (q : CoordinateSpace m) :
    (symmetricCoordinateMeasurableEquiv m).symm q=fromSymmetric q := rfl

end
end RicciVerification.HeisenbergSymmetricCoordinates

#print axioms RicciVerification.HeisenbergSymmetricCoordinates.horizontalPairing
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.alternatingPairing
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.horizontalPairing_add
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.horizontalPairing_smul
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.alternatingPairing_eq_sub
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.alternatingPairing_smul_right
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.toSymmetric
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.fromSymmetric
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.fromSymmetric_toSymmetric
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.toSymmetric_fromSymmetric
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricMul
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.toSymmetric_mul
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.toSymmetric_dilation
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.contDiff_toSymmetric
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.contDiff_fromSymmetric
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateEquiv
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateHomeomorph
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateMeasurableEquiv
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateHomeomorph_apply
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateHomeomorph_symm_apply
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateMeasurableEquiv_apply
#print axioms RicciVerification.HeisenbergSymmetricCoordinates.symmetricCoordinateMeasurableEquiv_symm_apply