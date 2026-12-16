module

public import RicciVerification.GrushinRoundPairChainUpper

/-! Coarse distances and weights in the actual closed source solid and
literal target parents, plus the genuine source gap between nonadjacent
children. These estimates do not assume a global embedding. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidCylinder_dist_le_three (q p : roundSolidCylinder) :
    dist (q : UnitSpace) (p : UnitSpace)≤3 := by
  have hh : |(q : UnitSpace) 2-(p : UnitSpace) 2|≤1 := by
    rw [abs_le]
    constructor <;> linarith only [q.property.2.1,q.property.2.2,p.property.2.1,p.property.2.2]
  have hc : dist (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))≤2 := by
    have h := dist_triangle (crossCoordinates (q : UnitSpace)) 0 (crossCoordinates (p : UnitSpace))
    rw [dist_zero_right,dist_zero_left] at h
    linarith only [h,q.property.1,p.property.1]
  linarith only [dist_le_cross_add_height (q : UnitSpace) (p : UnitSpace),hh,hc]

 theorem roundSolidPairWeight_le_five (q p : roundSolidCylinder) : roundSolidPairWeight q p≤5 := by
  have h := roundSolidCylinder_dist_le_three q p
  unfold roundSolidPairWeight
  linarith only [h,q.property.1,p.property.1]

 theorem roundSolidLimit_dist_le_twenty_eight (k : Bool) (q p : roundSolidCylinder) :
    dist (roundSolidLimit k q) (roundSolidLimit k p)≤28 := by
  have h := dist_triangle (roundSolidLimit k q) 0 (roundSolidLimit k p)
  rw [dist_zero_right,dist_zero_left] at h
  linarith only [h,roundSolidLimit_norm k q,roundSolidLimit_norm k p]

 theorem roundSolidSourceChild_nonadjacent_source_gap (i j : Fin 49) (hij : i.val+1<j.val)
    (q p : roundSolidCylinder) :
    (1/49 : ℝ)≤dist (roundSolidSourceChild i q : UnitSpace) (roundSolidSourceChild j p : UnitSpace) := by
  have hijR : (i.val : ℝ)+2≤(j.val : ℝ) := by exact_mod_cast (show i.val+2≤j.val by omega)
  have hv : (1/49 : ℝ)≤(roundSolidSourceChild j p : UnitSpace) 2-(roundSolidSourceChild i q : UnitSpace) 2 := by
    simp only [roundSolidSourceChild_apply,roundSourceChildMap_height]
    linarith only [hijR,q.property.2.2,p.property.2.1]
  have hh := coordinate_abs_sub_le_dist (roundSolidSourceChild j p : UnitSpace) (roundSolidSourceChild i q : UnitSpace) 2
  rw [dist_comm (roundSolidSourceChild j p : UnitSpace) (roundSolidSourceChild i q : UnitSpace)] at hh
  exact hv.trans ((le_abs_self _).trans hh)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCylinder_dist_le_three
#print axioms RicciVerification.Grushin.Wu.roundSolidPairWeight_le_five
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_dist_le_twenty_eight
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_nonadjacent_source_gap
