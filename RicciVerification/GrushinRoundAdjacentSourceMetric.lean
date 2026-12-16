module

public import RicciVerification.GrushinRoundAdjacentSourceGeometry

/-! Exact transverse and height decomposition for adjacent source
children, with genuine Euclidean three-dimensional distances. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidSourceChild_adjacent_face_norms (i : Fin 48) (q p : roundSolidCylinder) :
    (‖crossCoordinates (roundSolidSourceChild i.castSucc (roundSolidTop q) : UnitSpace)‖=
      ‖crossCoordinates (roundSolidSourceChild i.castSucc q : UnitSpace)‖) ∧
    (‖crossCoordinates (roundSolidSourceChild i.castSucc (roundSolidTop p) : UnitSpace)‖=
      ‖crossCoordinates (roundSolidSourceChild i.succ p : UnitSpace)‖) := by
  simp only [roundSolidSourceChild_cross_norm,roundSolidTop_cross,and_self]

 theorem roundSolidSourceChild_adjacent_face_distance (i : Fin 48) (q p : roundSolidCylinder) :
    dist (roundSolidSourceChild i.castSucc (roundSolidTop q) : UnitSpace)
      (roundSolidSourceChild i.castSucc (roundSolidTop p) : UnitSpace)=
        dist (crossCoordinates (roundSolidSourceChild i.castSucc q : UnitSpace))
          (crossCoordinates (roundSolidSourceChild i.succ p : UnitSpace)) := by
  calc
    _ = (1/49 : ℝ)*dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace)) := by
      rw [roundSolidSourceChild_apply,roundSolidSourceChild_apply,roundSourceChildMap_dist,
        roundSolidTop_apply,roundSolidTop_apply,dist_joinCrossHeight_same_height]
    _ = _ := by
      rw [roundSolidSourceChild_apply,roundSolidSourceChild_apply,roundSourceChildMap_cross,
        roundSourceChildMap_cross,crossSpace_dist_smul,abs_of_pos (by norm_num : (0 : ℝ)<1/49)]

 theorem roundSolidSourceChild_adjacent_distance_sq (i : Fin 48) (q p : roundSolidCylinder) :
    (dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace))^2=
      (dist (roundSolidSourceChild i.castSucc (roundSolidTop q) : UnitSpace)
        (roundSolidSourceChild i.castSucc (roundSolidTop p) : UnitSpace))^2+
          ((1-(q : UnitSpace) 2)/49+((p : UnitSpace) 2)/49)^2 := by
  have hh : (roundSolidSourceChild i.castSucc q : UnitSpace) 2-(roundSolidSourceChild i.succ p : UnitSpace) 2=
      -((1-(q : UnitSpace) 2)/49+((p : UnitSpace) 2)/49) := by
    have h := roundSolidSourceChild_adjacent_height_gap i q p
    linarith only [h]
  rw [dist_sq_cross_height,←roundSolidSourceChild_adjacent_face_distance,hh,neg_sq]

 theorem roundSolidSourceChild_adjacent_height_le (i : Fin 48) (q p : roundSolidCylinder) :
    (1-(q : UnitSpace) 2)/49+((p : UnitSpace) 2)/49≤
      dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace) := by
  have hg0 : 0≤((1-(q : UnitSpace) 2)+(p : UnitSpace) 2)/49 := by
    linarith only [q.property.2.2,p.property.2.1]
  have hh := coordinate_abs_sub_le_dist (roundSolidSourceChild i.succ p : UnitSpace)
    (roundSolidSourceChild i.castSucc q : UnitSpace) 2
  rw [roundSolidSourceChild_adjacent_height_gap,abs_of_nonneg hg0,
    dist_comm (roundSolidSourceChild i.succ p : UnitSpace) (roundSolidSourceChild i.castSucc q : UnitSpace)] at hh
  linarith only [hh]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_face_norms
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_face_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_distance_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_height_le
