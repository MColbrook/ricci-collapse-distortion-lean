module

public import RicciVerification.GrushinRoundPairBoundaryChildren

/-! Genuine source geometry of two adjacent CLOSED children. A common
filled face is a literal equality of source points, including its axis.
Each of the three natural source legs is bounded by the direct distance.
No property of the limiting target map is needed for these identities. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidSourceChild_adjacent_cap (i : Fin 48) (p : roundSolidCylinder) :
    roundSolidSourceChild i.castSucc (roundSolidTop p)=
      roundSolidSourceChild i.succ (roundSolidBottom p) := by
  apply Subtype.ext
  simp only [roundSolidSourceChild_apply,roundSourceChildMap,roundSolidTop_apply,
    roundSolidBottom_apply,crossCoordinates_joinCrossHeight]
  congr 1
  norm_num [joinCrossHeight,Fin.val_castSucc,Fin.val_succ] <;> ring

 theorem roundSolidSourceChild_adjacent_height_gap (i : Fin 48) (q p : roundSolidCylinder) :
    (roundSolidSourceChild i.succ p : UnitSpace) 2-(roundSolidSourceChild i.castSucc q : UnitSpace) 2=
      ((1-(q : UnitSpace) 2)+(p : UnitSpace) 2)/49 := by
  simp only [roundSolidSourceChild_apply,roundSourceChildMap_height,Fin.val_castSucc,Fin.val_succ]
  push_cast
  ring

 theorem roundSolidSourceChild_adjacent_legs (i : Fin 48) (q p : roundSolidCylinder) :
    (dist (roundSolidSourceChild i.castSucc q : UnitSpace)
        (roundSolidSourceChild i.castSucc (roundSolidTop q) : UnitSpace)≤
      dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace)) ∧
    (dist (roundSolidSourceChild i.castSucc (roundSolidTop q) : UnitSpace)
        (roundSolidSourceChild i.castSucc (roundSolidTop p) : UnitSpace)≤
      dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace)) ∧
    (dist (roundSolidSourceChild i.castSucc (roundSolidTop p) : UnitSpace)
        (roundSolidSourceChild i.succ p : UnitSpace)≤
      dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace)) := by
  have hg0 : 0≤((1-(q : UnitSpace) 2)+(p : UnitSpace) 2)/49 := by
    linarith only [q.property.2.2,p.property.2.1]
  have hh := coordinate_abs_sub_le_dist (roundSolidSourceChild i.succ p : UnitSpace)
    (roundSolidSourceChild i.castSucc q : UnitSpace) 2
  rw [roundSolidSourceChild_adjacent_height_gap,abs_of_nonneg hg0,
    dist_comm (roundSolidSourceChild i.succ p : UnitSpace) (roundSolidSourceChild i.castSucc q : UnitSpace)] at hh
  refine ⟨?_,?_,?_⟩
  · have hv : dist (roundSolidSourceChild i.castSucc q : UnitSpace)
        (roundSolidSourceChild i.castSucc (roundSolidTop q) : UnitSpace)=(1/49 : ℝ)*(1-(q : UnitSpace) 2) := by
      rw [roundSolidSourceChild_apply,roundSolidSourceChild_apply,roundSourceChildMap_dist,roundSolidTop_distance]
    rw [hv]
    linarith only [hh,p.property.2.1]
  · calc
      _ = (1/49 : ℝ)*dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace)) := by
        rw [roundSolidSourceChild_apply,roundSolidSourceChild_apply,roundSourceChildMap_dist,
          roundSolidTop_apply,roundSolidTop_apply,dist_joinCrossHeight_same_height]
      _ = dist (crossCoordinates (roundSolidSourceChild i.castSucc q : UnitSpace))
          (crossCoordinates (roundSolidSourceChild i.succ p : UnitSpace)) := by
        rw [roundSolidSourceChild_apply,roundSolidSourceChild_apply,roundSourceChildMap_cross,
          roundSourceChildMap_cross,crossSpace_dist_smul,abs_of_pos (by norm_num : (0 : ℝ)<1/49)]
      _≤_ := crossCoordinates_dist_le _ _
  · have hv : dist (roundSolidSourceChild i.castSucc (roundSolidTop p) : UnitSpace)
        (roundSolidSourceChild i.succ p : UnitSpace)=(1/49 : ℝ)*(p : UnitSpace) 2 := by
      rw [roundSolidSourceChild_adjacent_cap,roundSolidSourceChild_apply,roundSolidSourceChild_apply,
        roundSourceChildMap_dist,dist_comm (roundSolidBottom p : UnitSpace) (p : UnitSpace),roundSolidBottom_distance]
    rw [hv]
    linarith only [hh,q.property.2.2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_cap
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_height_gap
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_adjacent_legs
