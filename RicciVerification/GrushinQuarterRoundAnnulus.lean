module

public import RicciVerification.GrushinQuarterAnnulusAlgebra
public import RicciVerification.GrushinStripPieces

/-! Genuine quarter-turn isometries of the ORIGINAL round source annulus,
with the actual inverse. The source inner radius1/49, outer radius1 and
height0..1 are retained; all radial and cap boundaries are included. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem quarterInput_height (t : Fin 4) (q : UnitSpace) : quarterInput t q 2=q 2 := rfl

 theorem quarterInput_mem_roundAnnulusCylinder_iff (t : Fin 4) (q : UnitSpace) :
    q∈roundAnnulusCylinder ↔ quarterInput t q∈roundAnnulusCylinder := by
  change (‖crossCoordinates q‖∈Icc (1/49 : ℝ) 1 ∧ q 2∈Icc (0 : ℝ) 1) ↔
    (‖crossCoordinates (quarterInput t q)‖∈Icc (1/49 : ℝ) 1 ∧ quarterInput t q 2∈Icc (0 : ℝ) 1)
  rw [crossCoordinates_quarterInput,quarterCross_norm,quarterInput_height]

 def quarterRoundAnnulusHomeomorph (t : Fin 4) : roundAnnulusCylinder≃ₜroundAnnulusCylinder :=
    (quarterHomeomorph t).subtype (quarterInput_mem_roundAnnulusCylinder_iff t)

 theorem quarterRoundAnnulusHomeomorph_apply (t : Fin 4) (q : roundAnnulusCylinder) :
    (quarterRoundAnnulusHomeomorph t q : UnitSpace)=quarterInput t (q : UnitSpace) := rfl

 theorem quarterRoundAnnulusHomeomorph_symm_apply (t : Fin 4) (q : roundAnnulusCylinder) :
    ((quarterRoundAnnulusHomeomorph t).symm q : UnitSpace)=quarterInput (quarterInverse t) (q : UnitSpace) := rfl

 theorem quarterRoundAnnulusHomeomorph_isometry (t : Fin 4) : Isometry (quarterRoundAnnulusHomeomorph t) := by
  apply Isometry.of_dist_eq
  intro q w
  change dist (quarterRoundAnnulusHomeomorph t q : UnitSpace) (quarterRoundAnnulusHomeomorph t w : UnitSpace)=
    dist (q : UnitSpace) (w : UnitSpace)
  rw [quarterRoundAnnulusHomeomorph_apply,quarterRoundAnnulusHomeomorph_apply]
  exact quarterInput_dist t (q : UnitSpace) (w : UnitSpace)

 theorem quarterRoundAnnulusHomeomorph_symm_isometry (t : Fin 4) : Isometry (quarterRoundAnnulusHomeomorph t).symm := by
  apply Isometry.of_dist_eq
  intro q w
  change dist ((quarterRoundAnnulusHomeomorph t).symm q : UnitSpace) ((quarterRoundAnnulusHomeomorph t).symm w : UnitSpace)=
    dist (q : UnitSpace) (w : UnitSpace)
  rw [quarterRoundAnnulusHomeomorph_symm_apply,quarterRoundAnnulusHomeomorph_symm_apply]
  exact quarterInput_dist (quarterInverse t) (q : UnitSpace) (w : UnitSpace)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterInput_height
#print axioms RicciVerification.Grushin.Wu.quarterInput_mem_roundAnnulusCylinder_iff
#print axioms RicciVerification.Grushin.Wu.quarterRoundAnnulusHomeomorph
#print axioms RicciVerification.Grushin.Wu.quarterRoundAnnulusHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.quarterRoundAnnulusHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.quarterRoundAnnulusHomeomorph_isometry
#print axioms RicciVerification.Grushin.Wu.quarterRoundAnnulusHomeomorph_symm_isometry
