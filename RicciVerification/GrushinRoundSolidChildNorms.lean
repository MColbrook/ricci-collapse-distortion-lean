module

public import RicciVerification.GrushinRoundSolidFixedPoint

/-! True cross norms of actual selected child preimages and source
quarter turns. They pay finite radial depth in the genuine recursion;
no continuity of the longitudinal selector is asserted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidChildPreimage_cross_norm (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤1/49) :
    ‖crossCoordinates (roundSolidChildPreimage q hr : UnitSpace)‖=49*‖crossCoordinates (q : UnitSpace)‖ := by
  change ‖crossCoordinates (joinCrossHeight ((49 : ℝ) • crossCoordinates (q : UnitSpace))
    (roundHeightCellParameter (roundSolidLevel q) : ℝ))‖=_
  rw [crossCoordinates_joinCrossHeight,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]

 theorem quarterRoundSolidHomeomorph_cross_norm (t : Fin 4) (q : roundSolidCylinder) :
    ‖crossCoordinates (quarterRoundSolidHomeomorph t q : UnitSpace)‖=‖crossCoordinates (q : UnitSpace)‖ := by
  rw [quarterRoundSolidHomeomorph_apply,crossCoordinates_quarterInput,quarterCross_norm]

 theorem roundSolidLevel_quarter (t : Fin 4) (q : roundSolidCylinder) :
    roundSolidLevel (quarterRoundSolidHomeomorph t q)=roundSolidLevel q := by
  apply Subtype.ext
  change (quarterRoundSolidHomeomorph t q : UnitSpace) 2=(q : UnitSpace) 2
  rw [quarterRoundSolidHomeomorph_apply,quarterInput_height]

 theorem roundHeightCell_quarter (t : Fin 4) (q : roundSolidCylinder) :
    roundHeightCell (roundSolidLevel (quarterRoundSolidHomeomorph t q))=roundHeightCell (roundSolidLevel q) := by
  rw [roundSolidLevel_quarter]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_cross_norm
#print axioms RicciVerification.Grushin.Wu.quarterRoundSolidHomeomorph_cross_norm
#print axioms RicciVerification.Grushin.Wu.roundSolidLevel_quarter
#print axioms RicciVerification.Grushin.Wu.roundHeightCell_quarter
