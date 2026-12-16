module

public import RicciVerification.GrushinRoundEndpointEscape

/-! Actual source projections to the two FILLED caps, with exact genuine
Euclidean distances and the actual limiting cap values. These source
projections are not assumed to be inverses of target projections. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidBottom (q : roundSolidCylinder) : roundSolidCylinder :=
    roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 false

 def roundSolidTop (q : roundSolidCylinder) : roundSolidCylinder :=
    roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 true

 theorem roundSolidBottom_apply (q : roundSolidCylinder) :
    (roundSolidBottom q : UnitSpace)=joinCrossHeight (crossCoordinates (q : UnitSpace)) 0 := rfl

 theorem roundSolidTop_apply (q : roundSolidCylinder) :
    (roundSolidTop q : UnitSpace)=joinCrossHeight (crossCoordinates (q : UnitSpace)) 1 := rfl

 theorem roundSolidBottom_cross (q : roundSolidCylinder) :
    crossCoordinates (roundSolidBottom q : UnitSpace)=crossCoordinates (q : UnitSpace) :=
    roundSolidCapPoint_cross _ _ false

 theorem roundSolidTop_cross (q : roundSolidCylinder) :
    crossCoordinates (roundSolidTop q : UnitSpace)=crossCoordinates (q : UnitSpace) :=
    roundSolidCapPoint_cross _ _ true

 theorem roundSolidBottom_distance (q : roundSolidCylinder) :
    dist (q : UnitSpace) (roundSolidBottom q : UnitSpace)=(q : UnitSpace) 2 := by
  change dist (q : UnitSpace) (roundEntryProjection (q : UnitSpace))=(q : UnitSpace) 2
  rw [roundEntryProjection_distance,abs_of_nonneg q.property.2.1]

 theorem roundSolidTop_distance (q : roundSolidCylinder) :
    dist (q : UnitSpace) (roundSolidTop q : UnitSpace)=1-(q : UnitSpace) 2 := by
  apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr q.property.2.2)).mp
  have hz : (roundSolidTop q : UnitSpace) 2=1 := rfl
  rw [dist_sq_cross_height,roundSolidTop_cross,hz,dist_self]
  norm_num only [zero_pow (by decide : 2≠0),zero_add] <;> ring

 theorem roundSolidBottom_eq_self_iff (q : roundSolidCylinder) :
    roundSolidBottom q=q ↔ (q : UnitSpace) 2=0 := by
  constructor
  · intro h
    have ht := congrArg (fun w : roundSolidCylinder => (w : UnitSpace) 2) h
    change 0=(q : UnitSpace) 2 at ht
    exact ht.symm
  · intro h
    exact (roundSolidCylinder_eq_cap q false h).symm

 theorem roundSolidTop_eq_self_iff (q : roundSolidCylinder) :
    roundSolidTop q=q ↔ (q : UnitSpace) 2=1 := by
  constructor
  · intro h
    have ht := congrArg (fun w : roundSolidCylinder => (w : UnitSpace) 2) h
    change 1=(q : UnitSpace) 2 at ht
    exact ht.symm
  · intro h
    exact (roundSolidCylinder_eq_cap q true h).symm

 theorem roundSolidLimit_bottom_value (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidBottom q)=
      joinCrossHeight (roundSolidCapProfile (crossCoordinates (q : UnitSpace)) q.property.1) 0 := by
  cases k
  · exact roundSolidLimit_I_cap_zero _ _
  · exact roundSolidLimit_L_cap_zero _ _

 theorem roundSolidLimit_top_value (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k (roundSolidTop q)=
      roundPrototypeReflection k (joinCrossHeight (roundSolidCapProfile (crossCoordinates (q : UnitSpace)) q.property.1) 0) := by
  cases k
  · have h := roundSolidLimit_I_cap_one (crossCoordinates (q : UnitSpace)) q.property.1
    simpa [roundSolidTop,roundPrototypeReflection,iReflectionHomeomorph,iBlockReflection,joinCrossHeight] using h
  · exact roundSolidLimit_L_cap_one _ _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidBottom
#print axioms RicciVerification.Grushin.Wu.roundSolidTop
#print axioms RicciVerification.Grushin.Wu.roundSolidBottom_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidTop_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidBottom_cross
#print axioms RicciVerification.Grushin.Wu.roundSolidTop_cross
#print axioms RicciVerification.Grushin.Wu.roundSolidBottom_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidTop_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidBottom_eq_self_iff
#print axioms RicciVerification.Grushin.Wu.roundSolidTop_eq_self_iff
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_bottom_value
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_top_value
