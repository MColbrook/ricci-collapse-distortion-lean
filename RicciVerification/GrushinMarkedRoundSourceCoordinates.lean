module

public import RicciVerification.GrushinFiniteRoundShellHomeomorph

/-! Actual original round source coordinates, retaining the pi/4 corner
rotation. The round radius runs from1/49 to1; height is z/7. Its image under
the ORIGINAL marked chart has square radius3/7+(18/7)s and heightz. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] markedStraightAnnulusHomeomorph iShellSourceSquareCylinderHomeomorph

 def iRoundShellCornerDirection (θ : sphere (0 : CrossSpace) 1) : sphere (0 : CrossSpace) 1 :=
    ⟨cornerRotation (θ : CrossSpace),by
      rw [mem_sphere_zero_iff_norm,cornerRotation_norm]
      exact mem_sphere_zero_iff_norm.mp θ.property⟩

 def iRoundShellRadius (s : AngularContractionTime) : ℝ := 1/49+(48/49)*(s : ℝ)

 theorem iRoundShellRadius_bounds (s : AngularContractionTime) :
    (1/49 : ℝ)≤ iRoundShellRadius s ∧ iRoundShellRadius s≤1 := by
  unfold iRoundShellRadius
  constructor <;> linarith only [s.property.1,s.property.2]

 theorem roundToSquare_positive_unit_ray {r : ℝ} (hr : 0<r) (θ : sphere (0 : CrossSpace) 1) :
    roundToSquare (r • (θ : CrossSpace))=squareRadius r • unitSquareDirection θ := by
  have hn : ‖(θ : CrossSpace)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  have hg : 0<crossGauge (θ : CrossSpace) := crossGauge_pos_of_norm_pos (by rw [hn];norm_num)
  unfold roundToSquare unitSquareDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one,crossGauge_smul,abs_of_pos hr,smul_smul,smul_smul]
  congr 1
  field_simp [hr.ne',hg.ne']

 def iRoundShellSourcePoint
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) : UnitSpace :=
    joinCrossHeight (iRoundShellRadius a.1.1 • (a.1.2 : CrossSpace)) ((a.2 : ℝ)/7)

 theorem iRoundShellSourcePoint_mem
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iRoundShellSourcePoint a∈roundAnnulusCylinder := by
  have hr0 : 0< iRoundShellRadius a.1.1 :=
    (show (0 : ℝ)<1/49 by norm_num).trans_le (iRoundShellRadius_bounds a.1.1).1
  have hn : ‖(a.1.2 : CrossSpace)‖=1 := mem_sphere_zero_iff_norm.mp a.1.2.property
  constructor
  · change ‖crossCoordinates (iRoundShellSourcePoint a)‖∈Icc (1/49 : ℝ) 1
    rw [iRoundShellSourcePoint,crossCoordinates_joinCrossHeight,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,hn,mul_one]
    exact iRoundShellRadius_bounds a.1.1
  · change (a.2 : ℝ)/7∈Icc (0 : ℝ) 1
    constructor <;> linarith only [a.2.property.1,a.2.property.2]

 theorem iRoundShellSourcePoint_marked_image
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    markedStraightAnnulusMap (iRoundShellSourcePoint a)=
      iShellSourceSquareCylinderPoint ((a.1.1,iRoundShellCornerDirection a.1.2),a.2) := by
  have hr0 : 0< iRoundShellRadius a.1.1 :=
    (show (0 : ℝ)<1/49 by norm_num).trans_le (iRoundShellRadius_bounds a.1.1).1
  unfold markedStraightAnnulusMap straightAnnulusMap roundCylinderRotation iRoundShellSourcePoint
  rw [crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight,cornerRotation_smul]
  change joinCrossHeight (roundToSquare (iRoundShellRadius a.1.1 • (iRoundShellCornerDirection a.1.2 : CrossSpace)))
    (7*((a.2 : ℝ)/7))=_
  rw [roundToSquare_positive_unit_ray hr0,show 7*((a.2 : ℝ)/7)=(a.2 : ℝ) by ring]
  unfold iShellSourceSquareCylinderPoint iShellSourceSquarePoint
  congr 2
  unfold squareRadius iRoundShellRadius iShellSourceSquareRadius
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iRoundShellCornerDirection
#print axioms RicciVerification.Grushin.Wu.iRoundShellRadius
#print axioms RicciVerification.Grushin.Wu.iRoundShellRadius_bounds
#print axioms RicciVerification.Grushin.Wu.roundToSquare_positive_unit_ray
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourcePoint
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourcePoint_mem
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourcePoint_marked_image
