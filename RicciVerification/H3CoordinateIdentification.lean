module

public import RicciVerification.H3TwoLegTopology
public import RicciVerification.HeisenbergSymmetricFlow
public import RicciVerification.HeisenbergPointedLineGoodFlags
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Actual rank-one coordinate identification for the two-leg H3 charts.

This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review author drafted the
upstream generic coordinate, flow, Y-chart and essential-phase suppliers
and participated in the CK/NY strategy. The author is excluded from
independent complete-body reviews of this implementation. No Lean, SSH,
native checks, native logs or Comparator were run by this draft author.

The source is EXACTLY HeisenbergCoordinateMeasure.CoordinateSpace 1,
namely ((Fin 1 -> R) x (Fin 1 -> R)) x R with its canonical finite-Pi/
ordinary-product topology and Lebesgue volume. The target is EXACTLY
H3TwoLeg.CoordinatePoint = (R x R) x R. Evaluation at zero and the
constant-function inverse form an actual continuous linear equivalence.
Lebesgue preservation in BOTH directions is proved using the canonical
Pi-unique theorem and product measures, with no determinant or
measure-preservation premise. No ordinary-product Euclidean isometry or
CC/intrinsic topology identification is asserted.

The actual nonsymmetric multiplication, horizontal exponential, right
flow and ordered two-leg endpoint commute with the identification.
Arbitrary-set essential interiors and AE predicates are transported.
The old-coordinate pointed predicates below retain ACTUAL membership
and RELATIVE real-line essential phases. Their four flags are exactly
the image of the Source_inventory-authored 35-declaration flag module.
No global ambient phase coverage, fixed-start one-leg null pullback,
open parameter region, converse phase inclusion, convexity,
classification or Naor--Young endpoint is manufactured by transport.

The canonical finite-Pi and product measure results retain Floris van
Doorn's Apache2 attribution. Continuous linear Pi/product equivalences
retain Kevin Buzzard's and Michael Rothgang's attribution; measurable
equivalences and MP symmetry retain the original pinned contributors'
credits, including Johannes Hoelzl, Mario Carneiro and Yury Kudryashov.
Owned H3 point coordinates, flow and phase modules retain their separate
draft/primary credits. The imported pointed flags and phase-transport
bodies retain Source_inventory authorship; this module does not count
its author as an independent reviewer of imported implementations. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace RicciVerification.H3CoordinateIdentification
noncomputable section
open HeisenbergCoordinateMeasure EssentialPhase

/-- Canonical evaluation at the unique Fin 1 coordinate. -/
def scalarLinearEquiv : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

theorem scalarLinearEquiv_apply (x : Fin 1 → ℝ) :
    scalarLinearEquiv x=x 0 := rfl

theorem scalarLinearEquiv_symm_apply (x : ℝ) :
    scalarLinearEquiv.symm x=(fun _ : Fin 1 => x) := rfl

theorem scalarLinearEquiv_measurePreserving :
    MeasurePreserving scalarLinearEquiv
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) := by
  change MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume
  exact volume_preserving_funUnique (Fin 1) ℝ

theorem scalarLinearEquiv_symm_measurePreserving :
    MeasurePreserving scalarLinearEquiv.symm
      (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) := by
  change MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume
  exact MeasurePreserving.symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- The actual rank-one horizontal directions and their ordinary topology. -/
def horizontalLinearEquiv : HorizontalSpace 1 ≃L[ℝ] H3TwoLeg.Horizontal :=
  scalarLinearEquiv.prodCongr scalarLinearEquiv

theorem horizontalLinearEquiv_apply (v : HorizontalSpace 1) :
    horizontalLinearEquiv v=(v.1 0,v.2 0) := rfl

theorem horizontalLinearEquiv_symm_apply (v : H3TwoLeg.Horizontal) :
    horizontalLinearEquiv.symm v=HeisenbergSymmetricFlow.rankOneHorizontal v := rfl

theorem horizontalLinearEquiv_measurePreserving :
    MeasurePreserving horizontalLinearEquiv
      (volume : Measure (HorizontalSpace 1)) (volume : Measure H3TwoLeg.Horizontal) := by
  change MeasurePreserving (Prod.map scalarLinearEquiv scalarLinearEquiv)
    ((volume : Measure (Fin 1 → ℝ)).prod (volume : Measure (Fin 1 → ℝ)))
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  exact scalarLinearEquiv_measurePreserving.prod scalarLinearEquiv_measurePreserving

theorem horizontalLinearEquiv_symm_measurePreserving :
    MeasurePreserving horizontalLinearEquiv.symm
      (volume : Measure H3TwoLeg.Horizontal) (volume : Measure (HorizontalSpace 1)) := by
  change MeasurePreserving (Prod.map scalarLinearEquiv.symm scalarLinearEquiv.symm)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
    ((volume : Measure (Fin 1 → ℝ)).prod (volume : Measure (Fin 1 → ℝ)))
  exact scalarLinearEquiv_symm_measurePreserving.prod scalarLinearEquiv_symm_measurePreserving

/-- Actual nonsymmetric H3 point coordinates, not a new point-type instance. -/
def coordinateLinearEquiv : CoordinateSpace 1 ≃L[ℝ] H3TwoLeg.CoordinatePoint :=
  horizontalLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem coordinateLinearEquiv_apply (x : CoordinateSpace 1) :
    coordinateLinearEquiv x=((x.1.1 0,x.1.2 0),x.2) := rfl

theorem coordinateLinearEquiv_symm_apply (x : H3TwoLeg.CoordinatePoint) :
    coordinateLinearEquiv.symm x=((fun _ : Fin 1 => x.1.1,
      fun _ : Fin 1 => x.1.2),x.2) := rfl

theorem coordinateLinearEquiv_measurePreserving :
    MeasurePreserving coordinateLinearEquiv
      (volume : Measure (CoordinateSpace 1)) (volume : Measure H3TwoLeg.CoordinatePoint) := by
  change MeasurePreserving (Prod.map horizontalLinearEquiv (id : ℝ → ℝ))
    ((volume : Measure (HorizontalSpace 1)).prod (volume : Measure ℝ))
    ((volume : Measure H3TwoLeg.Horizontal).prod (volume : Measure ℝ))
  exact horizontalLinearEquiv_measurePreserving.prod (MeasurePreserving.id volume)

theorem coordinateLinearEquiv_symm_measurePreserving :
    MeasurePreserving coordinateLinearEquiv.symm
      (volume : Measure H3TwoLeg.CoordinatePoint) (volume : Measure (CoordinateSpace 1)) := by
  change MeasurePreserving (Prod.map horizontalLinearEquiv.symm (id : ℝ → ℝ))
    ((volume : Measure H3TwoLeg.Horizontal).prod (volume : Measure ℝ))
    ((volume : Measure (HorizontalSpace 1)).prod (volume : Measure ℝ))
  exact horizontalLinearEquiv_symm_measurePreserving.prod (MeasurePreserving.id volume)

def coordinateHomeomorph : CoordinateSpace 1 ≃ₜ H3TwoLeg.CoordinatePoint :=
  coordinateLinearEquiv.toHomeomorph

theorem coordinateLinearEquiv_pointEquiv (p : HeisenbergPoint 1) :
    coordinateLinearEquiv (pointEquiv 1 p)=H3TwoLeg.pointCoordinates p := rfl

theorem coordinateLinearEquiv_symm_pointCoordinates (x : H3TwoLeg.CoordinatePoint) :
    pointEquiv 1 (H3TwoLeg.pointCoordinates.symm x)=coordinateLinearEquiv.symm x := rfl

theorem coordinateMul_identification (x y : CoordinateSpace 1) :
    coordinateLinearEquiv (HeisenbergCoordinateMeasure.coordinateMul x y)=
      H3TwoLeg.coordinateMul (coordinateLinearEquiv x) (coordinateLinearEquiv y) := by
  change ((x.1.1 0+y.1.1 0,x.1.2 0+y.1.2 0),
      x.2+y.2+∑ j : Fin 1,x.1.1 j*y.1.2 j)=
    ((x.1.1 0+y.1.1 0,x.1.2 0+y.1.2 0),
      x.2+y.2+x.1.1 0*y.1.2 0)
  simp only [Fin.sum_univ_one]

theorem horizontalExp_identification (v : HorizontalSpace 1) :
    HeisenbergSymmetricFlow.horizontalExp v=
      H3TwoLeg.horizontalExp (horizontalLinearEquiv v) := by
  apply HeisenbergPoint.ext
  · funext j
    change v.1 j=v.1 0
    exact congrArg v.1 (Subsingleton.elim j (0 : Fin 1))
  · funext j
    change v.2 j=v.2 0
    exact congrArg v.2 (Subsingleton.elim j (0 : Fin 1))
  · change (∑ j : Fin 1,v.1 j*v.2 j)/2=v.1 0*v.2 0/2
    rw [Fin.sum_univ_one]

theorem horizontalExp_symm_identification (v : H3TwoLeg.Horizontal) :
    HeisenbergSymmetricFlow.horizontalExp (horizontalLinearEquiv.symm v)=
      H3TwoLeg.horizontalExp v := by
  rw [horizontalExp_identification,horizontalLinearEquiv.apply_symm_apply]

/-- Actual right multiplication by the actual old H3 exponential. -/
def rightFlow (v : H3TwoLeg.Horizontal) (t : ℝ) (x : H3TwoLeg.CoordinatePoint) :
    H3TwoLeg.CoordinatePoint :=
  H3TwoLeg.coordinateMul x (H3TwoLeg.pointCoordinates (H3TwoLeg.horizontalExp (t • v)))

theorem coordinateRightFlow_identification (v : HorizontalSpace 1) (t : ℝ)
    (x : CoordinateSpace 1) :
    coordinateLinearEquiv (HeisenbergSymmetricFlow.coordinateRightFlow v t x)=
      rightFlow (horizontalLinearEquiv v) t (coordinateLinearEquiv x) := by
  unfold HeisenbergSymmetricFlow.coordinateRightFlow rightFlow
  rw [coordinateMul_identification,coordinateLinearEquiv_pointEquiv,
    horizontalExp_identification,horizontalLinearEquiv.map_smul]

theorem coordinateRightFlow_symm_identification (v : H3TwoLeg.Horizontal) (t : ℝ)
    (x : H3TwoLeg.CoordinatePoint) :
    coordinateLinearEquiv
      (HeisenbergSymmetricFlow.coordinateRightFlow
        (horizontalLinearEquiv.symm v) t (coordinateLinearEquiv.symm x))=
      rightFlow v t x := by
  rw [coordinateRightFlow_identification,horizontalLinearEquiv.apply_symm_apply,
    coordinateLinearEquiv.apply_symm_apply]

theorem pointCoordinates_endpoint (p : HeisenbergPoint 1) (v w : H3TwoLeg.Horizontal) :
    H3TwoLeg.pointCoordinates (H3TwoLeg.endpoint p v w)=
      rightFlow w 1 (rightFlow v 1 (H3TwoLeg.pointCoordinates p)) := by
  unfold H3TwoLeg.endpoint rightFlow
  rw [H3TwoLeg.pointCoordinates_mul,H3TwoLeg.pointCoordinates_mul]
  simp only [one_smul]

/-- In particular the two legs stay in the actual p*exp(v)*exp(w) order. -/
theorem twoLeg_endpoint_identification (p : HeisenbergPoint 1) (v w : HorizontalSpace 1) :
    coordinateLinearEquiv
      (HeisenbergSymmetricFlow.coordinateRightFlow w 1
        (HeisenbergSymmetricFlow.coordinateRightFlow v 1 (pointEquiv 1 p)))=
      H3TwoLeg.pointCoordinates
        (H3TwoLeg.endpoint p (horizontalLinearEquiv v) (horizontalLinearEquiv w)) := by
  rw [coordinateRightFlow_identification,coordinateRightFlow_identification,
    coordinateLinearEquiv_pointEquiv]
  exact (pointCoordinates_endpoint p (horizontalLinearEquiv v) (horizontalLinearEquiv w)).symm

/-- Arbitrary sets, not only Borel sets, have their actual image measure. -/
theorem volume_coordinate_image (E : Set (CoordinateSpace 1)) :
    volume (coordinateLinearEquiv '' E)=volume E :=
  EssentialPhaseTransport.measure_image_homeomorph coordinateHomeomorph volume volume
    coordinateLinearEquiv_measurePreserving coordinateLinearEquiv_symm_measurePreserving E

theorem phaseInterior_coordinate_image (E : Set (CoordinateSpace 1)) :
    phaseInterior (volume : Measure H3TwoLeg.CoordinatePoint) (coordinateLinearEquiv '' E)=
      coordinateLinearEquiv '' phaseInterior (volume : Measure (CoordinateSpace 1)) E :=
  EssentialPhaseTransport.phaseInterior_image coordinateHomeomorph volume volume
    coordinateLinearEquiv_measurePreserving coordinateLinearEquiv_symm_measurePreserving E

theorem phaseInterior_coordinate_preimage (E : Set H3TwoLeg.CoordinatePoint) :
    phaseInterior (volume : Measure (CoordinateSpace 1)) (coordinateLinearEquiv ⁻¹' E)=
      coordinateLinearEquiv ⁻¹' phaseInterior (volume : Measure H3TwoLeg.CoordinatePoint) E :=
  HeisenbergPointedLineGoodFlags.phaseInterior_preimage_homeomorph
    coordinateHomeomorph volume volume coordinateLinearEquiv_measurePreserving
    coordinateLinearEquiv_symm_measurePreserving E

/-- Arbitrary predicates need not be measurable for AE pullback. -/
theorem ae_coordinate_iff (P : H3TwoLeg.CoordinatePoint → Prop) :
    (∀ᵐ x : H3TwoLeg.CoordinatePoint ∂volume,P x) ↔
      ∀ᵐ x : CoordinateSpace 1 ∂volume,P (coordinateLinearEquiv x) := by
  constructor
  · intro h
    exact EssentialPhaseTransport.ae_comp_of_measurePreserving
      coordinateLinearEquiv_measurePreserving h
  · intro h
    have hb := EssentialPhaseTransport.ae_comp_of_measurePreserving
      coordinateLinearEquiv_symm_measurePreserving h
    simpa only [coordinateLinearEquiv.apply_symm_apply] using hb

/-- The real-line cut in the old scalar H3 point coordinates. -/
def lineCut (E : Set H3TwoLeg.CoordinatePoint) (v : H3TwoLeg.Horizontal)
    (x : H3TwoLeg.CoordinatePoint) : Set ℝ := {t | rightFlow v t x∈E}

theorem lineCut_identification (E : Set H3TwoLeg.CoordinatePoint)
    (v : HorizontalSpace 1) (x : CoordinateSpace 1) :
    HeisenbergHorizontalLineNoAlternation.lineCut (coordinateLinearEquiv ⁻¹' E) v x=
      lineCut E (horizontalLinearEquiv v) (coordinateLinearEquiv x) := by
  ext t
  change (coordinateLinearEquiv
    (HeisenbergSymmetricFlow.coordinateRightFlow v t x)∈E) ↔
      rightFlow (horizontalLinearEquiv v) t (coordinateLinearEquiv x)∈E
  rw [coordinateRightFlow_identification]

def phaseGoodAtTime (E : Set H3TwoLeg.CoordinatePoint) (v : H3TwoLeg.Horizontal)
    (x : H3TwoLeg.CoordinatePoint) (t : ℝ) : Prop :=
  (rightFlow v t x∈E ∧ t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)) ∨
    (rightFlow v t x∉E ∧ t∈phaseInterior (volume : Measure ℝ) (lineCut E v x)ᶜ)

def pointedGood (E : Set H3TwoLeg.CoordinatePoint) (v : H3TwoLeg.Horizontal)
    (x : H3TwoLeg.CoordinatePoint) : Prop :=
  RealAENoAlternation.AENoAlternation (lineCut E v x) ∧ phaseGoodAtTime E v x 0

def fourGoodFlags (E : Set H3TwoLeg.CoordinatePoint) (x : H3TwoLeg.CoordinatePoint)
    (v w : H3TwoLeg.Horizontal) : Prop :=
  pointedGood E v x ∧
    pointedGood E v (rightFlow v 1 x) ∧
      pointedGood E w (rightFlow v 1 x) ∧
        pointedGood E w (rightFlow w 1 (rightFlow v 1 x))

theorem phaseGoodAtTime_identification (E : Set H3TwoLeg.CoordinatePoint)
    (v : HorizontalSpace 1) (x : CoordinateSpace 1) (t : ℝ) :
    HeisenbergPointedLineGoodFlags.phaseGoodAtTime
      (coordinateLinearEquiv ⁻¹' E) v x t ↔
      phaseGoodAtTime E (horizontalLinearEquiv v) (coordinateLinearEquiv x) t := by
  simp only [HeisenbergPointedLineGoodFlags.phaseGoodAtTime,phaseGoodAtTime,
    lineCut_identification,Set.mem_preimage,coordinateRightFlow_identification]

theorem pointedGood_identification (E : Set H3TwoLeg.CoordinatePoint)
    (v : HorizontalSpace 1) (x : CoordinateSpace 1) :
    HeisenbergPointedLineGoodFlags.pointedGood (coordinateLinearEquiv ⁻¹' E) v x ↔
      pointedGood E (horizontalLinearEquiv v) (coordinateLinearEquiv x) := by
  unfold HeisenbergPointedLineGoodFlags.pointedGood pointedGood
  rw [lineCut_identification,phaseGoodAtTime_identification]

theorem fourGoodFlags_identification (E : Set H3TwoLeg.CoordinatePoint)
    (x : CoordinateSpace 1) (v w : HorizontalSpace 1) :
    HeisenbergPointedLineGoodFlags.fourGoodFlags (coordinateLinearEquiv ⁻¹' E) x v w ↔
      fourGoodFlags E (coordinateLinearEquiv x)
        (horizontalLinearEquiv v) (horizontalLinearEquiv w) := by
  simp only [HeisenbergPointedLineGoodFlags.fourGoodFlags,fourGoodFlags,
    pointedGood_identification,coordinateRightFlow_identification]

/-- The genuine product identification for AE basepoint/direction configurations. -/
def configurationLinearEquiv :
    (CoordinateSpace 1×(HorizontalSpace 1×HorizontalSpace 1)) ≃L[ℝ]
      (H3TwoLeg.CoordinatePoint×(H3TwoLeg.Horizontal×H3TwoLeg.Horizontal)) :=
  coordinateLinearEquiv.prodCongr (horizontalLinearEquiv.prodCongr horizontalLinearEquiv)

theorem configurationLinearEquiv_measurePreserving :
    MeasurePreserving configurationLinearEquiv volume volume := by
  change MeasurePreserving
    (Prod.map coordinateLinearEquiv (Prod.map horizontalLinearEquiv horizontalLinearEquiv))
    ((volume : Measure (CoordinateSpace 1)).prod
      ((volume : Measure (HorizontalSpace 1)).prod (volume : Measure (HorizontalSpace 1))))
    ((volume : Measure H3TwoLeg.CoordinatePoint).prod
      ((volume : Measure H3TwoLeg.Horizontal).prod (volume : Measure H3TwoLeg.Horizontal)))
  exact coordinateLinearEquiv_measurePreserving.prod
    (horizontalLinearEquiv_measurePreserving.prod horizontalLinearEquiv_measurePreserving)

theorem configurationLinearEquiv_symm_measurePreserving :
    MeasurePreserving configurationLinearEquiv.symm volume volume := by
  change MeasurePreserving
    (Prod.map coordinateLinearEquiv.symm
      (Prod.map horizontalLinearEquiv.symm horizontalLinearEquiv.symm))
    ((volume : Measure H3TwoLeg.CoordinatePoint).prod
      ((volume : Measure H3TwoLeg.Horizontal).prod (volume : Measure H3TwoLeg.Horizontal)))
    ((volume : Measure (CoordinateSpace 1)).prod
      ((volume : Measure (HorizontalSpace 1)).prod (volume : Measure (HorizontalSpace 1))))
  exact coordinateLinearEquiv_symm_measurePreserving.prod
    (horizontalLinearEquiv_symm_measurePreserving.prod
      horizontalLinearEquiv_symm_measurePreserving)

/-- Transport of the actual joint four flags, retaining the joint AE scope. -/
theorem ae_joint_fourGoodFlags_of_generic
    (E : Set H3TwoLeg.CoordinatePoint)
    (h : ∀ᵐ q : CoordinateSpace 1×(HorizontalSpace 1×HorizontalSpace 1) ∂volume,
      HeisenbergPointedLineGoodFlags.fourGoodFlags (coordinateLinearEquiv ⁻¹' E)
        q.1 q.2.1 q.2.2) :
    ∀ᵐ q : H3TwoLeg.CoordinatePoint×(H3TwoLeg.Horizontal×H3TwoLeg.Horizontal) ∂volume,
      fourGoodFlags E q.1 q.2.1 q.2.2 := by
  have hb := EssentialPhaseTransport.ae_comp_of_measurePreserving
    configurationLinearEquiv_symm_measurePreserving h
  filter_upwards [hb] with q hq
  change HeisenbergPointedLineGoodFlags.fourGoodFlags (coordinateLinearEquiv ⁻¹' E)
    (coordinateLinearEquiv.symm q.1)
    (horizontalLinearEquiv.symm q.2.1) (horizontalLinearEquiv.symm q.2.2) at hq
  have hout := (fourGoodFlags_identification E (coordinateLinearEquiv.symm q.1)
    (horizontalLinearEquiv.symm q.2.1) (horizontalLinearEquiv.symm q.2.2)).mp hq
  simpa only [coordinateLinearEquiv.apply_symm_apply,
    horizontalLinearEquiv.apply_symm_apply] using hout

theorem ae_joint_fourGoodFlags_image (E : Set (CoordinateSpace 1))
    (h : ∀ᵐ q : CoordinateSpace 1×(HorizontalSpace 1×HorizontalSpace 1) ∂volume,
      HeisenbergPointedLineGoodFlags.fourGoodFlags E q.1 q.2.1 q.2.2) :
    ∀ᵐ q : H3TwoLeg.CoordinatePoint×(H3TwoLeg.Horizontal×H3TwoLeg.Horizontal) ∂volume,
      fourGoodFlags (coordinateLinearEquiv '' E) q.1 q.2.1 q.2.2 := by
  apply ae_joint_fourGoodFlags_of_generic (coordinateLinearEquiv '' E)
  simpa only [Set.preimage_image_eq _ coordinateLinearEquiv.injective] using h

/-- Actual instantiation of the proved 35-declaration module, not a new
assumption of ambient phase coverage or open two-leg propagation. -/
theorem ae_joint_fourGoodFlags_image_of_noAlternation (E : Set (CoordinateSpace 1))
    (hE : MeasurableSet E)
    (hmono : ∀ᵐ v ∂(volume : Measure (HorizontalSpace 1)),
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace 1)),
        RealAENoAlternation.AENoAlternation
          (HeisenbergHorizontalLineNoAlternation.lineCut E v x)) :
    ∀ᵐ q : H3TwoLeg.CoordinatePoint×(H3TwoLeg.Horizontal×H3TwoLeg.Horizontal) ∂volume,
      fourGoodFlags (coordinateLinearEquiv '' E) q.1 q.2.1 q.2.2 :=
  ae_joint_fourGoodFlags_image E
    (HeisenbergPointedLineGoodFlags.ae_joint_fourGoodFlags E hE hmono)

/-- The same actual result with the explicit AE basepoint, then AE v, then AE w scope. -/
theorem ae_fourGoodFlags_image_of_noAlternation (E : Set (CoordinateSpace 1))
    (hE : MeasurableSet E)
    (hmono : ∀ᵐ v ∂(volume : Measure (HorizontalSpace 1)),
      ∀ᵐ x ∂(volume : Measure (CoordinateSpace 1)),
        RealAENoAlternation.AENoAlternation
          (HeisenbergHorizontalLineNoAlternation.lineCut E v x)) :
    ∀ᵐ x : H3TwoLeg.CoordinatePoint ∂volume,
      ∀ᵐ v : H3TwoLeg.Horizontal ∂volume,
        ∀ᵐ w : H3TwoLeg.Horizontal ∂volume,
          fourGoodFlags (coordinateLinearEquiv '' E) x v w := by
  have hjoint := ae_joint_fourGoodFlags_image_of_noAlternation E hE hmono
  have hn : ∀ᵐ x : H3TwoLeg.CoordinatePoint ∂volume,
      ∀ᵐ vw : H3TwoLeg.Horizontal×H3TwoLeg.Horizontal ∂volume,
        fourGoodFlags (coordinateLinearEquiv '' E) x vw.1 vw.2 :=
    Measure.ae_ae_of_ae_prod hjoint
  filter_upwards [hn] with x hx
  exact Measure.ae_ae_of_ae_prod hx

end
end RicciVerification.H3CoordinateIdentification

#print axioms RicciVerification.H3CoordinateIdentification.scalarLinearEquiv
#print axioms RicciVerification.H3CoordinateIdentification.scalarLinearEquiv_apply
#print axioms RicciVerification.H3CoordinateIdentification.scalarLinearEquiv_symm_apply
#print axioms RicciVerification.H3CoordinateIdentification.scalarLinearEquiv_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.scalarLinearEquiv_symm_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.horizontalLinearEquiv
#print axioms RicciVerification.H3CoordinateIdentification.horizontalLinearEquiv_apply
#print axioms RicciVerification.H3CoordinateIdentification.horizontalLinearEquiv_symm_apply
#print axioms RicciVerification.H3CoordinateIdentification.horizontalLinearEquiv_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.horizontalLinearEquiv_symm_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv_apply
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv_symm_apply
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv_symm_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.coordinateHomeomorph
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv_pointEquiv
#print axioms RicciVerification.H3CoordinateIdentification.coordinateLinearEquiv_symm_pointCoordinates
#print axioms RicciVerification.H3CoordinateIdentification.coordinateMul_identification
#print axioms RicciVerification.H3CoordinateIdentification.horizontalExp_identification
#print axioms RicciVerification.H3CoordinateIdentification.horizontalExp_symm_identification
#print axioms RicciVerification.H3CoordinateIdentification.rightFlow
#print axioms RicciVerification.H3CoordinateIdentification.coordinateRightFlow_identification
#print axioms RicciVerification.H3CoordinateIdentification.coordinateRightFlow_symm_identification
#print axioms RicciVerification.H3CoordinateIdentification.pointCoordinates_endpoint
#print axioms RicciVerification.H3CoordinateIdentification.twoLeg_endpoint_identification
#print axioms RicciVerification.H3CoordinateIdentification.volume_coordinate_image
#print axioms RicciVerification.H3CoordinateIdentification.phaseInterior_coordinate_image
#print axioms RicciVerification.H3CoordinateIdentification.phaseInterior_coordinate_preimage
#print axioms RicciVerification.H3CoordinateIdentification.ae_coordinate_iff
#print axioms RicciVerification.H3CoordinateIdentification.lineCut
#print axioms RicciVerification.H3CoordinateIdentification.lineCut_identification
#print axioms RicciVerification.H3CoordinateIdentification.phaseGoodAtTime
#print axioms RicciVerification.H3CoordinateIdentification.pointedGood
#print axioms RicciVerification.H3CoordinateIdentification.fourGoodFlags
#print axioms RicciVerification.H3CoordinateIdentification.phaseGoodAtTime_identification
#print axioms RicciVerification.H3CoordinateIdentification.pointedGood_identification
#print axioms RicciVerification.H3CoordinateIdentification.fourGoodFlags_identification
#print axioms RicciVerification.H3CoordinateIdentification.configurationLinearEquiv
#print axioms RicciVerification.H3CoordinateIdentification.configurationLinearEquiv_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.configurationLinearEquiv_symm_measurePreserving
#print axioms RicciVerification.H3CoordinateIdentification.ae_joint_fourGoodFlags_of_generic
#print axioms RicciVerification.H3CoordinateIdentification.ae_joint_fourGoodFlags_image
#print axioms RicciVerification.H3CoordinateIdentification.ae_joint_fourGoodFlags_image_of_noAlternation
#print axioms RicciVerification.H3CoordinateIdentification.ae_fourGoodFlags_image_of_noAlternation
