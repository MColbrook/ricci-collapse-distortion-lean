module

public import RicciVerification.L1FiniteDilations
public import RicciVerification.L1ScalarAssembly

/-! Actual unit-mass measurable cylinders in the true finite-dilation
state space. Canonical scalar L1 assembly therefore adjoins actual real
horizontal coordinates with an exact sum norm in one scalar L1 target. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def stateUnitCylinder : Set State := Ioc (0 : ℝ) 1 ×ˢ (univ : Set (Circle × Circle))
lemma stateUnitCylinder_measurable : MeasurableSet stateUnitCylinder :=
  measurableSet_Ioc.prod MeasurableSet.univ
lemma stateUnitCylinder_measure : stateMeasure stateUnitCylinder = 1 := by
  rw [stateMeasure,stateUnitCylinder,Measure.prod_prod,←univ_prod_univ,Measure.prod_prod]
  norm_num [AddCircle.measure_univ]

def dilationUnitSet (J : ℕ) : Set (Fin (J+1) × State) := {0} ×ˢ stateUnitCylinder
lemma dilationUnitSet_measurable (J : ℕ) : MeasurableSet (dilationUnitSet J) :=
  (measurableSet_singleton (0 : Fin (J+1))).prod stateUnitCylinder_measurable
lemma dilationUnitSet_measure (J : ℕ) : dilationStateMeasure (J+1) (dilationUnitSet J) = 1 := by
  rw [dilationStateMeasure,dilationUnitSet,Measure.prod_prod,Measure.count_singleton,stateUnitCylinder_measure]
  norm_num

/-- Actual scalar L1 augmentation of the actual finite-dilation target,
with the two real coordinates and the original L1 norm added exactly. -/
theorem adjoin_dilation_horizontal {X : Type*} (J : ℕ) (x y : X → ℝ)
    (F : X → (Fin (J+1) × State) →₁[dilationStateMeasure (J+1)] ℝ) :
    ∃ G : X → (Fin 3 × (Fin (J+1) × State)) →₁[
      (Measure.count : Measure (Fin 3)).prod (dilationStateMeasure (J+1))] ℝ,
      ∀ a b, ‖G b-G a‖ = |x b-x a|+|y b-y a|+‖F b-F a‖ :=
  adjoin_two_real_coordinates (dilationUnitSet_measurable J) (dilationUnitSet_measure J) x y F

#print axioms stateUnitCylinder_measure
#print axioms dilationUnitSet_measure
#print axioms adjoin_dilation_horizontal

end
end RicciVerification.L1Endpoint
