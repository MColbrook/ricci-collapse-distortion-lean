module

public import RicciVerification.GrushinQuarterRoundAnnulus
public import RicciVerification.GrushinFiniteRoundShellMarking

/-! Quarter turns of the ACTUAL original round source coordinates and
square-ray tube parameters. The full pi/4 corner rotation commutes with
every quarter turn; radial source time and original tube time are retained. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def quarterCircleDirection (t : Fin 4) (θ : sphere (0 : CrossSpace) 1) : sphere (0 : CrossSpace) 1 :=
    ⟨quarterCross t (θ : CrossSpace),by
      rw [mem_sphere_zero_iff_norm,quarterCross_norm]
      exact mem_sphere_zero_iff_norm.mp θ.property⟩

 theorem unitSquareDirection_quarterCircle (t : Fin 4) (θ : sphere (0 : CrossSpace) 1) :
    unitSquareDirection (quarterCircleDirection t θ)=quarterCross t (unitSquareDirection θ) := by
  change (1/crossGauge (quarterCross t (θ : CrossSpace))) • quarterCross t (θ : CrossSpace)=
    quarterCross t ((1/crossGauge (θ : CrossSpace)) • (θ : CrossSpace))
  rw [quarterCross_gauge,quarterCross_smul]

 theorem iRoundShellCornerDirection_quarterCircle (t : Fin 4) (θ : sphere (0 : CrossSpace) 1) :
    iRoundShellCornerDirection (quarterCircleDirection t θ)=quarterCircleDirection t (iRoundShellCornerDirection θ) := by
  apply Subtype.ext
  exact cornerRotation_quarterCross t (θ : CrossSpace)

 theorem quarterInput_iRoundShellSourcePoint (t : Fin 4)
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    quarterInput t (iRoundShellSourcePoint a)=
      iRoundShellSourcePoint ((a.1.1,quarterCircleDirection t a.1.2),a.2) := by
  change quarterInput t (joinCrossHeight (iRoundShellRadius a.1.1 • (a.1.2 : CrossSpace)) ((a.2 : ℝ)/7))=
    joinCrossHeight (iRoundShellRadius a.1.1 • quarterCross t (a.1.2 : CrossSpace)) ((a.2 : ℝ)/7)
  rw [quarterInput_joinCrossHeight,quarterCross_smul]

 theorem quarterRoundAnnulusHomeomorph_parameter (t : Fin 4)
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    quarterRoundAnnulusHomeomorph t (iRoundShellSourceParameter a)=
      iRoundShellSourceParameter ((a.1.1,quarterCircleDirection t a.1.2),a.2) := by
  apply Subtype.ext
  rw [quarterRoundAnnulusHomeomorph_apply]
  change quarterInput t (iRoundShellSourcePoint a)=_
  exact quarterInput_iRoundShellSourcePoint t a

 theorem quarterInput_squareRayCylinderParameter (t : Fin 4) {r : ℝ} (hr0 : 0≤r) (hr : r≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    quarterInput t (squareRayCylinderParameter hr0 hr z θ : UnitSpace)=
      (squareRayCylinderParameter hr0 hr z (quarterCircleDirection t θ) : UnitSpace) := by
  change quarterInput t (joinCrossHeight (r • unitSquareDirection θ) (7*(z : ℝ)))=
    joinCrossHeight (r • unitSquareDirection (quarterCircleDirection t θ)) (7*(z : ℝ))
  rw [quarterInput_joinCrossHeight,unitSquareDirection_quarterCircle,quarterCross_smul]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterCircleDirection
#print axioms RicciVerification.Grushin.Wu.unitSquareDirection_quarterCircle
#print axioms RicciVerification.Grushin.Wu.iRoundShellCornerDirection_quarterCircle
#print axioms RicciVerification.Grushin.Wu.quarterInput_iRoundShellSourcePoint
#print axioms RicciVerification.Grushin.Wu.quarterRoundAnnulusHomeomorph_parameter
#print axioms RicciVerification.Grushin.Wu.quarterInput_squareRayCylinderParameter
