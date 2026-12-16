module

public import RicciVerification.GrushinRoundSourceChildren

/-! The ACTUAL full solid round source cylinder and an explicit choice
of its original49 closed longitudinal cells. The chosen child inverse
stays inside the whole solid cylinder, including axis and closed seams.
Choice supplies an index, not an unproved geometric correspondence. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidCylinder : Set UnitSpace :=
    {q | ‖crossCoordinates q‖≤1 ∧ q 2∈Icc (0 : ℝ) 1}

 theorem roundAnnulusCylinder_subset_solid : roundAnnulusCylinder⊆roundSolidCylinder := by
  intro q hq
  exact ⟨hq.1.2,hq.2⟩

 def roundSolidAsAnnulus (q : roundSolidCylinder) (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    roundAnnulusCylinder := ⟨(q : UnitSpace),⟨⟨hr,q.property.1⟩,q.property.2⟩⟩

 theorem roundSolidAsAnnulus_apply (q : roundSolidCylinder) (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    (roundSolidAsAnnulus q hr : UnitSpace)=(q : UnitSpace) := rfl

 theorem roundHeightCell_exists (s : AngularContractionTime) :
    ∃j : Fin 49,49*(s : ℝ)∈Icc (j.val : ℝ) ((j.val : ℝ)+1) := by
  have hp : stripPoint 0 0 (49*(s : ℝ))∈parameterCylinder := by
    change (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7) ∧ (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7) ∧
      49*(s : ℝ)∈Icc (0 : ℝ) 49
    refine ⟨by norm_num,by norm_num,?_,?_⟩ <;> linarith only [s.property.1,s.property.2]
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover _).mpr hp)
  exact ⟨j,hj.2.2⟩

 def roundHeightCell (s : AngularContractionTime) : Fin 49 := Classical.choose (roundHeightCell_exists s)

 theorem roundHeightCell_bounds (s : AngularContractionTime) :
    49*(s : ℝ)∈Icc ((roundHeightCell s).val : ℝ) (((roundHeightCell s).val : ℝ)+1) :=
    Classical.choose_spec (roundHeightCell_exists s)

 def roundHeightCellParameter (s : AngularContractionTime) : AngularContractionTime :=
    ⟨49*(s : ℝ)-((roundHeightCell s).val : ℝ),by
      have h := roundHeightCell_bounds s
      constructor <;> linarith only [h.1,h.2]⟩

 theorem roundHeightCellParameter_reconstruct (s : AngularContractionTime) :
    (((roundHeightCell s).val : ℝ)+(roundHeightCellParameter s : ℝ))/49=(s : ℝ) := by
  change (((roundHeightCell s).val : ℝ)+(49*(s : ℝ)-((roundHeightCell s).val : ℝ)))/49=(s : ℝ)
  ring

 def roundSolidLevel (q : roundSolidCylinder) : AngularContractionTime := ⟨(q : UnitSpace) 2,q.property.2⟩

 def roundSolidChildPreimage (q : roundSolidCylinder) (hr : ‖crossCoordinates (q : UnitSpace)‖≤1/49) :
    roundSolidCylinder :=
    ⟨joinCrossHeight ((49 : ℝ) • crossCoordinates (q : UnitSpace)) (roundHeightCellParameter (roundSolidLevel q) : ℝ),by
      constructor
      · rw [crossCoordinates_joinCrossHeight,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
        nlinarith only [hr]
      · exact (roundHeightCellParameter (roundSolidLevel q)).property⟩

 theorem roundSolidChildPreimage_reconstruct (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤1/49) :
    roundSourceChildMap (roundHeightCell (roundSolidLevel q)) (roundSolidChildPreimage q hr : UnitSpace)=(q : UnitSpace) := by
  unfold roundSourceChildMap roundSolidChildPreimage
  rw [crossCoordinates_joinCrossHeight,smul_smul]
  norm_num only [show (1/49 : ℝ)*49=1 by norm_num,one_smul]
  have he := roundHeightCellParameter_reconstruct (roundSolidLevel q)
  change joinCrossHeight (crossCoordinates (q : UnitSpace))
    ((((roundHeightCell (roundSolidLevel q)).val : ℝ)+(roundHeightCellParameter (roundSolidLevel q) : ℝ))/49)=_
  rw [he]
  exact joinCrossHeight_crossCoordinates (q : UnitSpace)

 theorem quarterInput_mem_roundSolidCylinder_iff (t : Fin 4) (q : UnitSpace) :
    q∈roundSolidCylinder ↔ quarterInput t q∈roundSolidCylinder := by
  change (‖crossCoordinates q‖≤1 ∧ q 2∈Icc (0 : ℝ) 1) ↔
    (‖crossCoordinates (quarterInput t q)‖≤1 ∧ quarterInput t q 2∈Icc (0 : ℝ) 1)
  rw [crossCoordinates_quarterInput,quarterCross_norm,quarterInput_height]

 def quarterRoundSolidHomeomorph (t : Fin 4) : roundSolidCylinder≃ₜroundSolidCylinder :=
    (quarterHomeomorph t).subtype (quarterInput_mem_roundSolidCylinder_iff t)

 theorem quarterRoundSolidHomeomorph_apply (t : Fin 4) (q : roundSolidCylinder) :
    (quarterRoundSolidHomeomorph t q : UnitSpace)=quarterInput t (q : UnitSpace) := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCylinder
#print axioms RicciVerification.Grushin.Wu.roundAnnulusCylinder_subset_solid
#print axioms RicciVerification.Grushin.Wu.roundSolidAsAnnulus
#print axioms RicciVerification.Grushin.Wu.roundSolidAsAnnulus_apply
#print axioms RicciVerification.Grushin.Wu.roundHeightCell_exists
#print axioms RicciVerification.Grushin.Wu.roundHeightCell
#print axioms RicciVerification.Grushin.Wu.roundHeightCell_bounds
#print axioms RicciVerification.Grushin.Wu.roundHeightCellParameter
#print axioms RicciVerification.Grushin.Wu.roundHeightCellParameter_reconstruct
#print axioms RicciVerification.Grushin.Wu.roundSolidLevel
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_reconstruct
#print axioms RicciVerification.Grushin.Wu.quarterInput_mem_roundSolidCylinder_iff
#print axioms RicciVerification.Grushin.Wu.quarterRoundSolidHomeomorph
#print axioms RicciVerification.Grushin.Wu.quarterRoundSolidHomeomorph_apply
