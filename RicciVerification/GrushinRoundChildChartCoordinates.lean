module

public import RicciVerification.GrushinRoundSourceChildren

/-! Exact bridge from the ACTUAL original source-child outer cylinder to
its original tube-strip coordinates. Source child scale1/49 and target
reference scale7 are both explicit. Every original closed child interval
is covered, including its endpoint seams and all circle directions. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem markedStraightAnnulusMap_outerParameter (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    markedStraightAnnulusMap (roundOuterCylinderParameter s θ : UnitSpace)=
      joinCrossHeight ((3 : ℝ) • unitSquareDirection (iRoundShellCornerDirection θ)) (7*(s : ℝ)) := by
  change joinCrossHeight (roundToSquare (cornerRotation (θ : CrossSpace))) (7*(s : ℝ))=_
  congr 1
  have h := roundToSquare_positive_unit_ray (r:=1) (by norm_num) (iRoundShellCornerDirection θ)
  simpa only [one_smul,iRoundShellCornerDirection,show squareRadius 1=(3 : ℝ) by norm_num [squareRadius]] using h

 theorem squareRayCylinderParameter_child_height (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) (roundSourceChildOriginalHeight j s) θ : UnitSpace) 2=
      (j.val : ℝ)+(s : ℝ) := by
  rw [squareRayCylinderParameter_height,roundSourceChildOriginalHeight_formula]
  ring

 theorem squareRayCylinderParameter_child_mem_strip (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) (roundSourceChildOriginalHeight j s) θ : UnitSpace)∈parameterStrip j := by
  have h := (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) (roundSourceChildOriginalHeight j s) θ).property
  refine ⟨h.1,h.2.1,?_⟩
  rw [squareRayCylinderParameter_child_height]
  constructor <;> linarith only [s.property.1,s.property.2]

 theorem stripToSource_squareRay_child_chart (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    stripToSource j
      (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) (roundSourceChildOriginalHeight j s)
        (iRoundShellCornerDirection θ) : UnitSpace)=
      markedStraightAnnulusMap (roundOuterCylinderParameter s θ : UnitSpace) := by
  rw [markedStraightAnnulusMap_outerParameter]
  ext k
  fin_cases k
  · change 7*((3/7)*unitSquareDirection (iRoundShellCornerDirection θ) 0)=
      3*unitSquareDirection (iRoundShellCornerDirection θ) 0
    ring
  · change 7*((3/7)*unitSquareDirection (iRoundShellCornerDirection θ) 1)=
      3*unitSquareDirection (iRoundShellCornerDirection θ) 1
    ring
  · change 7*(7*(((j.val : ℝ)+(s : ℝ))/7)-(j.val : ℝ))=7*(s : ℝ)
    ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusMap_outerParameter
#print axioms RicciVerification.Grushin.Wu.squareRayCylinderParameter_child_height
#print axioms RicciVerification.Grushin.Wu.squareRayCylinderParameter_child_mem_strip
#print axioms RicciVerification.Grushin.Wu.stripToSource_squareRay_child_chart
