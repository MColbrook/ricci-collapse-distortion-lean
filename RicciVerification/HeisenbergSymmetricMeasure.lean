module

public import RicciVerification.HeisenbergSymmetricCoordinates
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.FunProp

/-! Actual product-volume preservation of the real symmetric-coordinate bridge.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate-measure and symmetric-chart planning and
is excluded from independent complete-body reviews of this implementation.
The author ran no Lean, SSH, native checks, logs or Comparator.

The proof is the actual horizontal identity and fiberwise vertical additive
translation skew product. It assumes no Jacobian or determinant formula.
Canonical skew-product measures retain Floris van Doorn's Apache2
attribution; additive-Haar translations retain Floris van Doorn's and the
original contributors' attribution; MeasurePreserving APIs retain Yury
Kudryashov's and the original Mathlib contributors' attribution.

All ranks, including zero, use canonical ordinary product Lebesgue volume.
Only the real vertical fiber needs its canonical additive-Haar instance;
the horizontal base map is the identity. Sigma-finiteness for the skew
product comes from the actual finite-Pi/product coordinate volumes.
The measurable equivalence yields exact image/preimage identities for
arbitrary sets, without adding a measurability hypothesis on those sets.
No raw-point measure/topology, CC metric equality, compactness, propagation
or halfspace classification is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory MeasureTheory.Measure

namespace RicciVerification.HeisenbergSymmetricMeasure
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates

/-- An ordinary product-coordinate vertical shear with measurable coefficient. -/
theorem verticalShift_measurePreserving {m : ℕ}
    (b : HorizontalSpace m→ℝ) (hb : Measurable b) :
    MeasurePreserving
      (fun q : CoordinateSpace m => (q.1,q.2+b q.1))
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) := by
  have hf :
      MeasurePreserving id (volume : Measure (HorizontalSpace m))
        (volume : Measure (HorizontalSpace m)) :=
    MeasurePreserving.id _
  have hgm :
      Measurable (Function.uncurry
        (fun (h : HorizontalSpace m) (z : ℝ) => z+b h)) :=
    measurable_snd.add (hb.comp measurable_fst)
  have hg :
      ∀ᵐ h : HorizontalSpace m ∂volume,
        (volume : Measure ℝ).map (fun z : ℝ => z+b h)=(volume : Measure ℝ) :=
    Filter.Eventually.of_forall
      (fun h => (measurePreserving_add_right (volume : Measure ℝ) (b h)).map_eq)
  change MeasurePreserving
    (fun q : HorizontalSpace m × ℝ => (q.1,q.2+b q.1))
    ((volume : Measure (HorizontalSpace m)).prod (volume : Measure ℝ))
    ((volume : Measure (HorizontalSpace m)).prod (volume : Measure ℝ))
  exact hf.skew_product hgm hg

theorem toSymmetric_measurePreserving (m : ℕ) :
    MeasurePreserving (toSymmetric (m:=m))
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) := by
  have hb : Measurable (fun h : HorizontalSpace m => -(horizontalPairing h/2)) := by
    apply Continuous.measurable
    unfold horizontalPairing
    fun_prop
  have h := verticalShift_measurePreserving
    (fun h : HorizontalSpace m => -(horizontalPairing h/2)) hb
  change MeasurePreserving
    (fun q : CoordinateSpace m => (q.1,q.2-horizontalPairing q.1/2))
    (volume : Measure (CoordinateSpace m)) (volume : Measure (CoordinateSpace m))
  simpa only [sub_eq_add_neg] using h

theorem fromSymmetric_measurePreserving (m : ℕ) :
    MeasurePreserving (fromSymmetric (m:=m))
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) := by
  have hb : Measurable (fun h : HorizontalSpace m => horizontalPairing h/2) := by
    apply Continuous.measurable
    unfold horizontalPairing
    fun_prop
  exact verticalShift_measurePreserving
    (fun h : HorizontalSpace m => horizontalPairing h/2) hb

theorem symmetricCoordinateMeasurableEquiv_measurePreserving (m : ℕ) :
    MeasurePreserving (symmetricCoordinateMeasurableEquiv m)
      (volume : Measure (CoordinateSpace m))
      (volume : Measure (CoordinateSpace m)) :=
  toSymmetric_measurePreserving m

theorem symmetricCoordinateMeasurableEquiv_volume_image (m : ℕ)
    (A : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m))
        (symmetricCoordinateMeasurableEquiv m '' A)=
      (volume : Measure (CoordinateSpace m)) A := by
  have h :=
    (symmetricCoordinateMeasurableEquiv_measurePreserving m).measure_preimage_equiv
      (symmetricCoordinateMeasurableEquiv m '' A)
  rw [Set.preimage_image_eq A (symmetricCoordinateMeasurableEquiv m).injective] at h
  exact h.symm

theorem symmetricCoordinateMeasurableEquiv_volume_preimage (m : ℕ)
    (A : Set (CoordinateSpace m)) :
    (volume : Measure (CoordinateSpace m))
        ((symmetricCoordinateMeasurableEquiv m) ⁻¹' A)=
      (volume : Measure (CoordinateSpace m)) A :=
  (symmetricCoordinateMeasurableEquiv_measurePreserving m).measure_preimage_equiv A

end
end RicciVerification.HeisenbergSymmetricMeasure

#print axioms RicciVerification.HeisenbergSymmetricMeasure.verticalShift_measurePreserving
#print axioms RicciVerification.HeisenbergSymmetricMeasure.toSymmetric_measurePreserving
#print axioms RicciVerification.HeisenbergSymmetricMeasure.fromSymmetric_measurePreserving
#print axioms RicciVerification.HeisenbergSymmetricMeasure.symmetricCoordinateMeasurableEquiv_measurePreserving
#print axioms RicciVerification.HeisenbergSymmetricMeasure.symmetricCoordinateMeasurableEquiv_volume_image
#print axioms RicciVerification.HeisenbergSymmetricMeasure.symmetricCoordinateMeasurableEquiv_volume_preimage