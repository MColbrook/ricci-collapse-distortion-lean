module

public import RicciVerification.HeisenbergSymmetricFlow
public import RicciVerification.HeisenbergSymmetricMeasure
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual lift of a GIVEN symplectic horizontal continuous linear equivalence.

Author: Codex AI agent lean_reuse_review, exclusively authorized to author this
NEW unexecuted module. The author previously participated in source/reuse
reviews, CK contact/incidence research and the separately credited transverse,
intersection, local-band and planar-band drafts. This authorship excludes the
author from independent complete-body review of this module and those drafts.
No Lean, native command, SSH, native log, helper, kernel or Comparator was run
by the author for this draft. Primary elaboration fixes/checks are separate.

For an ACTUAL horizontal CLE A, the coordinate lift is exactly
  fromSymmetric o (A x id) o toSymmetric.
Its actual raw central coordinate is
  z + (horizontalPairing(A h) - horizontalPairing(h))/2.
In particular, raw z is not generally fixed. The symmetric central coordinate
is fixed. All ranks, including zero, are retained; m=2 is the needed H5 case.

The supplied symplectic hypothesis explicitly says that A preserves the owned
actual alternatingPairing. It is used to prove actual symmetric-product and
actual nonsymmetric source-product covariance, then the actual horizontal-flow
covariance. No matrix/basis identification or determinant-one theorem is used.
Every plane-to-symplectic-frame or arbitrary-frame extension is a SEPARATE
unpaid theorem; no plane is assumed to come with A unless A is actually given.

Smooth global coordinate invertibility is constructed by composition of the
already proved polynomial symmetric-coordinate homeomorphism, the actual
product CLE, and the polynomial inverse chart. The inverse is the same lift
of A.symm. These are ordinary real product-coordinate statements; no global
topology/measure instance on raw HeisenbergPoint or CC isometry is installed.
The raw-point lift is algebraically conjugated through the actual pointEquiv.

Both directions are nonsingular for canonical coordinate volume. This only
requires that the middle map is a CLE: the canonical EqHaar linear-map theorem
uses its invertible determinant, NOT determinant one. The two polynomial
coordinate shears are reused with their actual measure-preserving proofs.
Arbitrary null sets and arbitrary AE predicates are allowed by the canonical
quasi-measure-preserving APIs. Exact volume preservation of A is not asserted.

Owned reuse retains the mathematical_review draft/primary-fix provenance in
HeisenbergSymmetricCoordinates, HeisenbergSymmetricFlow and
HeisenbergSymmetricMeasure, and all earlier actual coordinate/group suppliers.
Canonical product CLEs retain Michael Rothgang's 2025 Apache 2.0 notice.
EqHaar retains Floris van Doorn's and Sebastien Gouezel's 2021 Apache 2.0 notice;
QuasiMeasurePreserving retains Johannes Hoelzl's and Mario Carneiro's 2017
Apache 2.0 notice. The 2019 determinant development retains Johannes Hoelzl,
Patrick Massot, Casper Putz and Anne Baanen; the 2019 equivalence-calculus
interfaces retain Jeremy Avigad, Sebastien Gouezel and Yury Kudryashov.
Homeomorphism and finite-product interfaces retain their original notices. The matrix
symplectic group was inspected as a reuse option but is not needed or assumed.

This pays a GIVEN-frame group/flow and measure-class bridge for conjugating
standard-coset arguments. It does not supply an arbitrary frame, an actual
coset disintegration in that frame, phase classification, or Naor--Young.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure

namespace RicciVerification.HeisenbergSymplecticLift
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates
  HeisenbergSymmetricFlow HeisenbergSymmetricMeasure

/-- The actual alternating form is preserved, with no matrix convention hidden. -/
def PreservesAlternating {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) : Prop :=
  ∀v w : HorizontalSpace m,alternatingPairing (A v) (A w)=alternatingPairing v w

theorem preservesAlternating_symm {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A) :
    PreservesAlternating A.symm := by
  intro v w
  have h := hA (A.symm v) (A.symm w)
  simpa only [A.apply_symm_apply] using h.symm

def symmetricLinearLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    CoordinateSpace m ≃L[ℝ] CoordinateSpace m :=
  A.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem symmetricLinearLift_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    symmetricLinearLift A q=(A q.1,q.2) := rfl

def coordinateLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (q : CoordinateSpace m) : CoordinateSpace m :=
  fromSymmetric (symmetricLinearLift A (toSymmetric q))

/-- The required raw-coordinate correction, with its exact sign and factor 2. -/
theorem coordinateLift_raw {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    coordinateLift A q=
      (A q.1,q.2+(horizontalPairing (A q.1)-horizontalPairing q.1)/2) := by
  apply Prod.ext
  · rfl
  · change q.2-horizontalPairing q.1/2+horizontalPairing (A q.1)/2=
      q.2+(horizontalPairing (A q.1)-horizontalPairing q.1)/2
    ring

theorem toSymmetric_coordinateLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    toSymmetric (coordinateLift A q)=symmetricLinearLift A (toSymmetric q) := by
  exact toSymmetric_fromSymmetric _

def coordinateLiftHomeomorph {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    CoordinateSpace m ≃ₜ CoordinateSpace m :=
  (symmetricCoordinateHomeomorph m).trans
    ((symmetricLinearLift A).toHomeomorph.trans (symmetricCoordinateHomeomorph m).symm)

theorem coordinateLiftHomeomorph_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    coordinateLiftHomeomorph A q=coordinateLift A q := rfl

theorem coordinateLiftHomeomorph_symm_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    (coordinateLiftHomeomorph A).symm q=coordinateLift A.symm q := rfl

theorem coordinateLift_symm_apply_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    coordinateLift A.symm (coordinateLift A q)=q := by
  have h := (coordinateLiftHomeomorph A).symm_apply_apply q
  simpa only [coordinateLiftHomeomorph_apply,coordinateLiftHomeomorph_symm_apply] using h

theorem coordinateLift_apply_symm_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (q : CoordinateSpace m) :
    coordinateLift A (coordinateLift A.symm q)=q := by
  have h := (coordinateLiftHomeomorph A).apply_symm_apply q
  simpa only [coordinateLiftHomeomorph_apply,coordinateLiftHomeomorph_symm_apply] using h

/-- The universal A statement also supplies the inverse C-infinity assertion
by applying it to the actual CLE A.symm. -/
theorem contDiff_coordinateLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    ContDiff ℝ ⊤ (coordinateLift A) := by
  change ContDiff ℝ ⊤ (fromSymmetric ∘ (symmetricLinearLift A) ∘ toSymmetric)
  exact (contDiff_fromSymmetric m).comp
    ((symmetricLinearLift A).contDiff.comp (contDiff_toSymmetric m))

theorem measurable_coordinateLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    Measurable (coordinateLift A) :=
  (contDiff_coordinateLift A).continuous.measurable

theorem symmetricLinearLift_mul {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (q p : CoordinateSpace m) :
    symmetricLinearLift A (symmetricMul q p)=
      symmetricMul (symmetricLinearLift A q) (symmetricLinearLift A p) := by
  apply Prod.ext
  · exact A.map_add q.1 p.1
  · change q.2+p.2+alternatingPairing q.1 p.1/2=
      q.2+p.2+alternatingPairing (A q.1) (A p.1)/2
    rw [hA q.1 p.1]

theorem coordinateLift_mul {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (q p : CoordinateSpace m) :
    coordinateLift A (coordinateMul q p)=
      coordinateMul (coordinateLift A q) (coordinateLift A p) := by
  apply (symmetricCoordinateEquiv m).injective
  change toSymmetric (coordinateLift A (coordinateMul q p))=
    toSymmetric (coordinateMul (coordinateLift A q) (coordinateLift A p))
  simpa only [toSymmetric_coordinateLift,toSymmetric_mul] using
    symmetricLinearLift_mul A hA (toSymmetric q) (toSymmetric p)

theorem coordinateLift_horizontalExp {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (v : HorizontalSpace m) :
    coordinateLift A (pointEquiv m (horizontalExp v))=
      pointEquiv m (horizontalExp (A v)) := by
  apply (symmetricCoordinateEquiv m).injective
  change toSymmetric (coordinateLift A (pointEquiv m (horizontalExp v)))=
    toSymmetric (pointEquiv m (horizontalExp (A v)))
  rw [toSymmetric_coordinateLift,toSymmetric_horizontalExp,toSymmetric_horizontalExp]
  rfl

theorem coordinateLift_rightFlow {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (v : HorizontalSpace m) (t : ℝ) (q : CoordinateSpace m) :
    coordinateLift A (coordinateRightFlow v t q)=
      coordinateRightFlow (A v) t (coordinateLift A q) := by
  unfold coordinateRightFlow
  rw [coordinateLift_mul A hA,coordinateLift_horizontalExp,A.map_smul]

theorem coordinateLift_fix_central {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (z : ℝ) :
    coordinateLift A ((0 : HorizontalSpace m),z)=((0 : HorizontalSpace m),z) := by
  rw [coordinateLift_raw]
  simp [horizontalPairing]

def pointLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (g : HeisenbergPoint m) : HeisenbergPoint m :=
  (pointEquiv m).symm (coordinateLift A (pointEquiv m g))

theorem pointEquiv_pointLift {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (g : HeisenbergPoint m) :
    pointEquiv m (pointLift A g)=coordinateLift A (pointEquiv m g) :=
  (pointEquiv m).apply_symm_apply _

def pointLiftEquiv {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    HeisenbergPoint m ≃ HeisenbergPoint m :=
  (pointEquiv m).trans
    ((coordinateLiftHomeomorph A).toEquiv.trans (pointEquiv m).symm)

theorem pointLiftEquiv_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (g : HeisenbergPoint m) :
    pointLiftEquiv A g=pointLift A g := rfl

theorem pointLiftEquiv_symm_apply {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (g : HeisenbergPoint m) :
    (pointLiftEquiv A).symm g=pointLift A.symm g := rfl

theorem pointLift_mul {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (g h : HeisenbergPoint m) :
    pointLift A (heisenbergMul g h)=heisenbergMul (pointLift A g) (pointLift A h) := by
  apply (pointEquiv m).injective
  rw [pointEquiv_pointLift,pointEquiv_mul,coordinateLift_mul A hA,
    pointEquiv_mul,pointEquiv_pointLift,pointEquiv_pointLift]

theorem pointLift_horizontalExp {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (v : HorizontalSpace m) :
    pointLift A (horizontalExp v)=horizontalExp (A v) := by
  apply (pointEquiv m).injective
  rw [pointEquiv_pointLift,coordinateLift_horizontalExp]

theorem pointLift_rightFlow {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) (hA : PreservesAlternating A)
    (g : HeisenbergPoint m) (v : HorizontalSpace m) (t : ℝ) :
    pointLift A (heisenbergMul g (horizontalExp (t • v)))=
      heisenbergMul (pointLift A g) (horizontalExp (t • A v)) := by
  rw [pointLift_mul A hA,pointLift_horizontalExp,A.map_smul]

/-- The actual middle CLE is nonsingular for coordinate volume. Its determinant
is only proved nonzero by invertibility; no determinant-one assertion occurs. -/
theorem symmetricLinearLift_quasiMeasurePreserving {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    QuasiMeasurePreserving (symmetricLinearLift A)
      (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m)) (volume : Measure (CoordinateVector m))
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (HorizontalSpace m)) (volume : Measure ℝ)
  have hdet : LinearMap.det
      ((symmetricLinearLift A).toContinuousLinearMap : CoordinateSpace m→ₗ[ℝ]CoordinateSpace m)≠0 :=
    (LinearEquiv.isUnit_det' (symmetricLinearLift A).toLinearEquiv).ne_zero
  exact MeasureTheory.Measure.ContinuousLinearMap.quasiMeasurePreserving
    (volume : Measure (CoordinateSpace m)) (symmetricLinearLift A).toContinuousLinearMap hdet

theorem coordinateLift_quasiMeasurePreserving {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m) :
    QuasiMeasurePreserving (coordinateLift A)
      (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m)) := by
  have h := (fromSymmetric_measurePreserving m).quasiMeasurePreserving.comp
    ((symmetricLinearLift_quasiMeasurePreserving A).comp
      (toSymmetric_measurePreserving m).quasiMeasurePreserving)
  change QuasiMeasurePreserving (fromSymmetric ∘ (symmetricLinearLift A) ∘ toSymmetric)
    (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m))
  exact h

/-- Arbitrary null target sets are allowed, with no extra measurability premise. -/
theorem coordinateLift_preimage_null {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (N : Set (CoordinateSpace m)) (hN : (volume : Measure (CoordinateSpace m)) N=0) :
    (volume : Measure (CoordinateSpace m)) (coordinateLift A ⁻¹' N)=0 :=
  (coordinateLift_quasiMeasurePreserving A).preimage_null hN

theorem coordinateLift_image_null {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (N : Set (CoordinateSpace m)) (hN : (volume : Measure (CoordinateSpace m)) N=0) :
    (volume : Measure (CoordinateSpace m)) (coordinateLift A '' N)=0 := by
  have hset : coordinateLift A '' N=coordinateLift A.symm ⁻¹' N := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change coordinateLift A.symm (coordinateLift A y)∈N
      rw [coordinateLift_symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨coordinateLift A.symm x,hx,coordinateLift_apply_symm_apply A x⟩
  rw [hset]
  exact coordinateLift_preimage_null A.symm N hN

/-- The inverse lift pays the converse; no common exceptional set over A is claimed. -/
theorem ae_coordinateLift_iff {m : ℕ}
    (A : HorizontalSpace m ≃L[ℝ] HorizontalSpace m)
    (P : CoordinateSpace m→Prop) :
    (∀ᵐ q : CoordinateSpace m ∂volume,P (coordinateLift A q)) ↔
      ∀ᵐ q : CoordinateSpace m ∂volume,P q := by
  constructor
  · intro h
    have hi := (coordinateLift_quasiMeasurePreserving A.symm).ae h
    simpa only [coordinateLift_apply_symm_apply] using hi
  · exact (coordinateLift_quasiMeasurePreserving A).ae

end
end RicciVerification.HeisenbergSymplecticLift
end

#print axioms RicciVerification.HeisenbergSymplecticLift.PreservesAlternating
#print axioms RicciVerification.HeisenbergSymplecticLift.preservesAlternating_symm
#print axioms RicciVerification.HeisenbergSymplecticLift.symmetricLinearLift
#print axioms RicciVerification.HeisenbergSymplecticLift.symmetricLinearLift_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_raw
#print axioms RicciVerification.HeisenbergSymplecticLift.toSymmetric_coordinateLift
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLiftHomeomorph
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLiftHomeomorph_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLiftHomeomorph_symm_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_symm_apply_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_apply_symm_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.contDiff_coordinateLift
#print axioms RicciVerification.HeisenbergSymplecticLift.measurable_coordinateLift
#print axioms RicciVerification.HeisenbergSymplecticLift.symmetricLinearLift_mul
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_mul
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_horizontalExp
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_rightFlow
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_fix_central
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLift
#print axioms RicciVerification.HeisenbergSymplecticLift.pointEquiv_pointLift
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLiftEquiv
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLiftEquiv_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLiftEquiv_symm_apply
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLift_mul
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLift_horizontalExp
#print axioms RicciVerification.HeisenbergSymplecticLift.pointLift_rightFlow
#print axioms RicciVerification.HeisenbergSymplecticLift.symmetricLinearLift_quasiMeasurePreserving
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_quasiMeasurePreserving
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_preimage_null
#print axioms RicciVerification.HeisenbergSymplecticLift.coordinateLift_image_null
#print axioms RicciVerification.HeisenbergSymplecticLift.ae_coordinateLift_iff

