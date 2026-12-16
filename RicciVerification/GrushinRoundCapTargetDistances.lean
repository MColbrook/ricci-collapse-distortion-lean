module

public import RicciVerification.GrushinRoundCapProjectionData
public import RicciVerification.GrushinVerticalScalarOrder

/-! Actual target cap distances reuse the earlier genuine Euclidean
same-height join identity. Entry/exit normals are controlled by distance
to ANY corresponding actual cap image. No target projection inverse or
whole-map reflection equivariance is asserted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_bottom_cap_distance (k : Bool) (q p : roundSolidCylinder) :
    dist (roundSolidLimit k (roundSolidBottom q)) (roundSolidLimit k (roundSolidBottom p))=
      dist (roundSolidCapProfile (crossCoordinates (q : UnitSpace)) q.property.1)
        (roundSolidCapProfile (crossCoordinates (p : UnitSpace)) p.property.1) := by
  rw [roundSolidLimit_bottom_value k q,roundSolidLimit_bottom_value k p,dist_joinCrossHeight_same_height]

 theorem roundSolidLimit_top_cap_distance (k : Bool) (q p : roundSolidCylinder) :
    dist (roundSolidLimit k (roundSolidTop q)) (roundSolidLimit k (roundSolidTop p))=
      dist (roundSolidCapProfile (crossCoordinates (q : UnitSpace)) q.property.1)
        (roundSolidCapProfile (crossCoordinates (p : UnitSpace)) p.property.1) := by
  rw [roundSolidLimit_top_value k q,roundSolidLimit_top_value k p,
    roundPrototypeReflection_dist,dist_joinCrossHeight_same_height]

 theorem roundSolidLimit_entry_le_cap_dist (k : Bool) (q p : roundSolidCylinder) :
    roundSolidLimit k q 2≤dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)) := by
  have h := coordinate_abs_sub_le_dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom p)) 2
  have hz : roundSolidLimit k (roundSolidBottom p) 2=0 := by rw [roundSolidLimit_bottom_value];rfl
  rw [hz,sub_zero,abs_of_nonneg (roundSolidLimit_face_normals_nonneg k q).1] at h
  exact h

 theorem roundSolidLimit_exit_le_cap_dist (k : Bool) (q p : roundSolidCylinder) :
    curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q)≤
      dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop p)) := by
  have h := coordinate_abs_sub_le_dist (roundPrototypeReflection k (roundSolidLimit k q))
    (roundPrototypeReflection k (roundSolidLimit k (roundSolidTop p))) 2
  have hz : roundPrototypeReflection k (roundSolidLimit k (roundSolidTop p)) 2=0 := by
    rw [roundSolidLimit_top_value,roundPrototypeReflection_involutive]
    rfl
  rw [hz,roundPrototypeReflection_entry,sub_zero,
    abs_of_nonneg (roundSolidLimit_face_normals_nonneg k q).2,roundPrototypeReflection_dist] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_bottom_cap_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_top_cap_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_entry_le_cap_dist
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_le_cap_dist
