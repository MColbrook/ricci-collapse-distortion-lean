module

public import RicciVerification.GrushinPositiveSquareRay

/-! Exact square-ray labels in the original cylinder at longitudinal
parameter time SEVEN times the supplied source height. These are source
parameters, not inverse physical-height parameters. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem squareRay_mem_rectangle {r : ℝ} (hr : 0≤r) (x : sphere (0 : CrossSpace) 1) :
    r • unitSquareDirection x∈referenceSectionRectangle r r 0 := by
  apply (referenceSquare_mem_iff _).mpr
  rw [crossGauge_smul,abs_of_nonneg hr,unitSquareDirection_crossGauge,mul_one]

 def squareRayCylinderParameter {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) : parameterCylinder :=
    horizontalSourceAt (horizontalSquareParameter hr ⟨r • unitSquareDirection x,squareRay_mem_rectangle hr0 x⟩) z

 theorem squareRayCylinderParameter_cross {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    crossCoordinates (squareRayCylinderParameter hr0 hr z x : UnitSpace)=r • unitSquareDirection x := by
  ext d
  fin_cases d <;> rfl

 theorem squareRayCylinderParameter_height {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (squareRayCylinderParameter hr0 hr z x : UnitSpace) 2=7*(z : ℝ) := rfl

 theorem squareRayCylinderParameter_dist {r s : ℝ} (hr0 : 0≤r) (hr : r≤3/7)
    (hs0 : 0≤s) (hs : s≤3/7) (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (squareRayCylinderParameter hr0 hr z x) (squareRayCylinderParameter hs0 hs w y)≤
      dist (r • unitSquareDirection x) (s • unitSquareDirection y)+7*dist z w := by
  let p : parameterCylinder := horizontalSquareParameter hr ⟨r • unitSquareDirection x,squareRay_mem_rectangle hr0 x⟩
  let q : parameterCylinder := horizontalSquareParameter hs ⟨s • unitSquareDirection y,squareRay_mem_rectangle hs0 y⟩
  change dist (horizontalSourceAt p z) (horizontalSourceAt q w)≤_
  calc
    _ ≤ dist (horizontalSourceAt p z) (horizontalSourceAt q z)+
        dist (horizontalSourceAt q z) (horizontalSourceAt q w) := dist_triangle _ _ _
    _ = _ := by
      rw [horizontalSourceAt_label_dist,horizontalSourceAt_dist]
      dsimp only [p,q]
      rw [horizontalSquareParameter_cross,horizontalSquareParameter_cross]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.squareRay_mem_rectangle
#print axioms RicciVerification.Grushin.Wu.squareRayCylinderParameter
#print axioms RicciVerification.Grushin.Wu.squareRayCylinderParameter_cross
#print axioms RicciVerification.Grushin.Wu.squareRayCylinderParameter_height
#print axioms RicciVerification.Grushin.Wu.squareRayCylinderParameter_dist
