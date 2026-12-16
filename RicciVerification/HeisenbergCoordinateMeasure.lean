module

public import RicciVerification.Heisenberg
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Generic finite-product coordinates and actual unit-box measure.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream H3 translation and lattice-tile planning and is
excluded from independent complete-body reviews of this implementation.
The author ran no Lean, SSH, native checks, logs or Comparator.

The coordinate translations adapt the owned H3CoordinateTranslations skew
proofs to finite sums. Canonical product/Pi measures and skew products retain
Floris van Doorn's Apache2 attribution; real Lebesgue volume retains Johannes
Holzl's, Sebastien Gouezel's and Yury Kudryashov's attribution; measure-
preserving APIs retain Yury Kudryashov's attribution. All original pinned
Mathlib/Lean authorship is retained.

Every rank m, including zero, uses ordinary finite-Pi and product coordinates.
No global topology/measure instance on HeisenbergPoint, CC identification,
dilated-box equality, coherent nesting, compactness or classification is
assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace RicciVerification.HeisenbergCoordinateMeasure
noncomputable section

abbrev CoordinateVector (m : ℕ) := Fin m → ℝ
abbrev HorizontalSpace (m : ℕ) := CoordinateVector m × CoordinateVector m
abbrev CoordinateSpace (m : ℕ) := HorizontalSpace m × ℝ

/-- An algebraic equivalence only, with no structure installed on the source type. -/
def pointEquiv (m : ℕ) : HeisenbergPoint m ≃ CoordinateSpace m where
  toFun g := ((g.x,g.y),g.z)
  invFun c := ⟨c.1.1,c.1.2,c.2⟩
  left_inv g := by cases g; rfl
  right_inv c := by rcases c with ⟨⟨x,y⟩,z⟩; rfl

def coordinateMul {m : ℕ} (a b : CoordinateSpace m) : CoordinateSpace m :=
  ((a.1.1+b.1.1,a.1.2+b.1.2),
    a.2+b.2+∑ j,a.1.1 j*b.1.2 j)

def coordinateInv {m : ℕ} (a : CoordinateSpace m) : CoordinateSpace m :=
  ((-a.1.1,-a.1.2),-a.2+∑ j,a.1.1 j*a.1.2 j)

theorem pointEquiv_mul {m : ℕ} (g h : HeisenbergPoint m) :
    pointEquiv m (heisenbergMul g h)=
      coordinateMul (pointEquiv m g) (pointEquiv m h) := rfl

theorem pointEquiv_inv {m : ℕ} (g : HeisenbergPoint m) :
    pointEquiv m (heisenbergInv g)=coordinateInv (pointEquiv m g) := rfl

def coordinateLeftTranslation {m : ℕ} (a g : CoordinateSpace m) :
    CoordinateSpace m := coordinateMul a g

def coordinateRightTranslation {m : ℕ} (a g : CoordinateSpace m) :
    CoordinateSpace m := coordinateMul g a

theorem contDiff_coordinateMul (m : ℕ) :
    ContDiff ℝ ⊤
      (fun q : CoordinateSpace m × CoordinateSpace m =>
        coordinateMul q.1 q.2) := by
  unfold coordinateMul
  fun_prop

theorem contDiff_coordinateLeftTranslation {m : ℕ} (a : CoordinateSpace m) :
    ContDiff ℝ ⊤ (coordinateLeftTranslation a) := by
  unfold coordinateLeftTranslation coordinateMul
  fun_prop

theorem contDiff_coordinateRightTranslation {m : ℕ} (a : CoordinateSpace m) :
    ContDiff ℝ ⊤ (coordinateRightTranslation a) := by
  unfold coordinateRightTranslation coordinateMul
  fun_prop

theorem coordinateLeftTranslation_measurePreserving {m : ℕ}
    (a : CoordinateSpace m) :
    MeasurePreserving (coordinateLeftTranslation a)
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m))
      (volume : Measure (CoordinateVector m))
  have hf :
      MeasurePreserving (fun h : HorizontalSpace m => a.1+h)
        (volume : Measure (HorizontalSpace m))
        (volume : Measure (HorizontalSpace m)) :=
    measurePreserving_add_left (volume : Measure (HorizontalSpace m)) a.1
  have hgm :
      Measurable (Function.uncurry
        (fun (h : HorizontalSpace m) (z : ℝ) =>
          a.2+z+∑ j,a.1.1 j*h.2 j)) := by
    apply Continuous.measurable
    change Continuous
      (fun q : HorizontalSpace m × ℝ =>
        a.2+q.2+∑ j,a.1.1 j*q.1.2 j)
    fun_prop
  have hg :
      ∀ᵐ h : HorizontalSpace m ∂volume,
        (volume : Measure ℝ).map
          (fun z : ℝ => a.2+z+∑ j,a.1.1 j*h.2 j) =
            (volume : Measure ℝ) := by
    apply Filter.Eventually.of_forall
    intro h
    have heq :
        (fun z : ℝ => a.2+z+∑ j,a.1.1 j*h.2 j) =
          (fun z : ℝ => (a.2+∑ j,a.1.1 j*h.2 j)+z) := by
      funext z
      ring
    rw [heq]
    exact (measurePreserving_add_left (volume : Measure ℝ)
      (a.2+∑ j,a.1.1 j*h.2 j)).map_eq
  change MeasurePreserving
    (fun q : HorizontalSpace m × ℝ =>
      (a.1+q.1,a.2+q.2+∑ j,a.1.1 j*q.1.2 j))
    ((volume : Measure (HorizontalSpace m)).prod (volume : Measure ℝ))
    ((volume : Measure (HorizontalSpace m)).prod (volume : Measure ℝ))
  exact hf.skew_product hgm hg

theorem coordinateRightTranslation_measurePreserving {m : ℕ}
    (a : CoordinateSpace m) :
    MeasurePreserving (coordinateRightTranslation a)
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m))
      (volume : Measure (CoordinateVector m))
  have hf :
      MeasurePreserving (fun h : HorizontalSpace m => h+a.1)
        (volume : Measure (HorizontalSpace m))
        (volume : Measure (HorizontalSpace m)) :=
    measurePreserving_add_right (volume : Measure (HorizontalSpace m)) a.1
  have hgm :
      Measurable (Function.uncurry
        (fun (h : HorizontalSpace m) (z : ℝ) =>
          z+a.2+∑ j,h.1 j*a.1.2 j)) := by
    apply Continuous.measurable
    change Continuous
      (fun q : HorizontalSpace m × ℝ =>
        q.2+a.2+∑ j,q.1.1 j*a.1.2 j)
    fun_prop
  have hg :
      ∀ᵐ h : HorizontalSpace m ∂volume,
        (volume : Measure ℝ).map
          (fun z : ℝ => z+a.2+∑ j,h.1 j*a.1.2 j) =
            (volume : Measure ℝ) := by
    apply Filter.Eventually.of_forall
    intro h
    have heq :
        (fun z : ℝ => z+a.2+∑ j,h.1 j*a.1.2 j) =
          (fun z : ℝ => z+(a.2+∑ j,h.1 j*a.1.2 j)) := by
      funext z
      ring
    rw [heq]
    exact (measurePreserving_add_right (volume : Measure ℝ)
      (a.2+∑ j,h.1 j*a.1.2 j)).map_eq
  change MeasurePreserving
    (fun q : HorizontalSpace m × ℝ =>
      (q.1+a.1,q.2+a.2+∑ j,q.1.1 j*a.1.2 j))
    ((volume : Measure (HorizontalSpace m)).prod (volume : Measure ℝ))
    ((volume : Measure (HorizontalSpace m)).prod (volume : Measure ℝ))
  exact hf.skew_product hgm hg

/-- The inverse is the actual source inverse, transported algebraically. -/
def coordinateLeftEquiv {m : ℕ} (a : CoordinateSpace m) :
    CoordinateSpace m ≃ CoordinateSpace m where
  toFun := coordinateLeftTranslation a
  invFun := coordinateLeftTranslation (coordinateInv a)
  left_inv b := by
    have h := congrArg (pointEquiv m)
      (show
        heisenbergMul (heisenbergInv ((pointEquiv m).symm a))
          (heisenbergMul ((pointEquiv m).symm a) ((pointEquiv m).symm b)) =
            (pointEquiv m).symm b from by
        rw [←heisenbergMul_assoc,heisenbergInv_mul,heisenbergIdentity_mul])
    simpa only [coordinateLeftTranslation,pointEquiv_mul,pointEquiv_inv,
      Equiv.apply_symm_apply] using h
  right_inv b := by
    have h := congrArg (pointEquiv m)
      (show
        heisenbergMul ((pointEquiv m).symm a)
          (heisenbergMul (heisenbergInv ((pointEquiv m).symm a))
            ((pointEquiv m).symm b)) =
              (pointEquiv m).symm b from by
        rw [←heisenbergMul_assoc,heisenbergMul_inv,heisenbergIdentity_mul])
    simpa only [coordinateLeftTranslation,pointEquiv_mul,pointEquiv_inv,
      Equiv.apply_symm_apply] using h

def coordinateLeftMeasurableEquiv {m : ℕ} (a : CoordinateSpace m) :
    CoordinateSpace m ≃ᵐ CoordinateSpace m where
  toEquiv := coordinateLeftEquiv a
  measurable_toFun := (contDiff_coordinateLeftTranslation a).continuous.measurable
  measurable_invFun :=
    (contDiff_coordinateLeftTranslation (coordinateInv a)).continuous.measurable

theorem coordinateLeftMeasurableEquiv_apply {m : ℕ}
    (a b : CoordinateSpace m) :
    coordinateLeftMeasurableEquiv a b=coordinateLeftTranslation a b := rfl

theorem coordinateLeftMeasurableEquiv_measurePreserving {m : ℕ}
    (a : CoordinateSpace m) :
    MeasurePreserving (coordinateLeftMeasurableEquiv a)
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) :=
  coordinateLeftTranslation_measurePreserving a

/-- The measurable equivalence gives exact image measure even for arbitrary sets. -/
theorem coordinateLeftMeasurableEquiv_volume_image {m : ℕ}
    (a : CoordinateSpace m) (S : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m))
        (coordinateLeftMeasurableEquiv a '' S) =
      (volume : Measure (CoordinateSpace m)) S := by
  have h :=
    (coordinateLeftMeasurableEquiv_measurePreserving a).measure_preimage_equiv
      (coordinateLeftMeasurableEquiv a '' S)
  rw [Set.preimage_image_eq S (coordinateLeftMeasurableEquiv a).injective] at h
  exact h.symm

def unitVectorBox (m : ℕ) : Set (CoordinateVector m) :=
  Set.pi univ (fun _ : Fin m => Ico (0 : ℝ) 1)

def coordinateUnitBox (m : ℕ) : Set (CoordinateSpace m) :=
  (unitVectorBox m ×ˢ unitVectorBox m) ×ˢ Ico (0 : ℝ) 1

theorem measurableSet_unitVectorBox (m : ℕ) :
    MeasurableSet (unitVectorBox m) := by
  unfold unitVectorBox
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem measurableSet_coordinateUnitBox (m : ℕ) :
    MeasurableSet (coordinateUnitBox m) := by
  exact ((measurableSet_unitVectorBox m).prod
    (measurableSet_unitVectorBox m)).prod measurableSet_Ico

/-- Empty finite products also have mass one, so m=0 is included. -/
theorem unitVectorBox_volume (m : ℕ) :
    (volume : Measure (CoordinateVector m)) (unitVectorBox m)=1 := by
  unfold unitVectorBox
  rw [volume_pi_pi]
  simp only [Real.volume_Ico,sub_zero,ENNReal.ofReal_one,Finset.prod_const_one]

theorem coordinateUnitBox_volume (m : ℕ) :
    (volume : Measure (CoordinateSpace m)) (coordinateUnitBox m)=1 := by
  simp only [coordinateUnitBox, Measure.volume_eq_prod, Measure.prod_prod,unitVectorBox_volume,
    Real.volume_Ico,sub_zero,ENNReal.ofReal_one,one_mul]

theorem mem_coordinateUnitBox {m : ℕ} (c : CoordinateSpace m) :
    c∈coordinateUnitBox m ↔
      (∀j,0≤c.1.1 j ∧ c.1.1 j<1) ∧
        (∀j,0≤c.1.2 j ∧ c.1.2 j<1) ∧ 0≤c.2 ∧ c.2<1 := by
  simp [coordinateUnitBox,unitVectorBox,Set.mem_pi,and_assoc]

end
end RicciVerification.HeisenbergCoordinateMeasure

#print axioms RicciVerification.HeisenbergCoordinateMeasure.CoordinateVector
#print axioms RicciVerification.HeisenbergCoordinateMeasure.HorizontalSpace
#print axioms RicciVerification.HeisenbergCoordinateMeasure.CoordinateSpace
#print axioms RicciVerification.HeisenbergCoordinateMeasure.pointEquiv
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateMul
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateInv
#print axioms RicciVerification.HeisenbergCoordinateMeasure.pointEquiv_mul
#print axioms RicciVerification.HeisenbergCoordinateMeasure.pointEquiv_inv
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftTranslation
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateRightTranslation
#print axioms RicciVerification.HeisenbergCoordinateMeasure.contDiff_coordinateMul
#print axioms RicciVerification.HeisenbergCoordinateMeasure.contDiff_coordinateLeftTranslation
#print axioms RicciVerification.HeisenbergCoordinateMeasure.contDiff_coordinateRightTranslation
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftTranslation_measurePreserving
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateRightTranslation_measurePreserving
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftEquiv
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftMeasurableEquiv
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftMeasurableEquiv_apply
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftMeasurableEquiv_measurePreserving
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateLeftMeasurableEquiv_volume_image
#print axioms RicciVerification.HeisenbergCoordinateMeasure.unitVectorBox
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateUnitBox
#print axioms RicciVerification.HeisenbergCoordinateMeasure.measurableSet_unitVectorBox
#print axioms RicciVerification.HeisenbergCoordinateMeasure.measurableSet_coordinateUnitBox
#print axioms RicciVerification.HeisenbergCoordinateMeasure.unitVectorBox_volume
#print axioms RicciVerification.HeisenbergCoordinateMeasure.coordinateUnitBox_volume
#print axioms RicciVerification.HeisenbergCoordinateMeasure.mem_coordinateUnitBox