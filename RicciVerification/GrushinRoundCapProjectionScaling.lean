module

public import RicciVerification.GrushinRoundCapProjectionData

/-! Source cap projections commute with the actual first/last source
children. Actual full-limit paired outputs have the exact TARGET
similarity factor1/7, retaining straight output-quarter and bent
source-quarter order. No global metric bound is a premise. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidBottom_sourceChild_first (q : roundSolidCylinder) :
    roundSolidBottom (roundSolidSourceChild 0 q)=roundSolidSourceChild 0 (roundSolidBottom q) := by
  apply Subtype.ext
  change joinCrossHeight (crossCoordinates (roundSourceChildMap 0 (q : UnitSpace))) 0=
    roundSourceChildMap 0 (joinCrossHeight (crossCoordinates (q : UnitSpace)) 0)
  rw [roundSourceChildMap_cross]
  unfold roundSourceChildMap
  rw [crossCoordinates_joinCrossHeight]
  congr 1
  norm_num [joinCrossHeight]

 theorem roundSolidTop_sourceChild_last (q : roundSolidCylinder) :
    roundSolidTop (roundSolidSourceChild 48 q)=roundSolidSourceChild 48 (roundSolidTop q) := by
  apply Subtype.ext
  change joinCrossHeight (crossCoordinates (roundSourceChildMap 48 (q : UnitSpace))) 1=
    roundSourceChildMap 48 (joinCrossHeight (crossCoordinates (q : UnitSpace)) 1)
  rw [roundSourceChildMap_cross]
  unfold roundSourceChildMap
  rw [crossCoordinates_joinCrossHeight]
  congr 1
  norm_num [joinCrossHeight]

 theorem roundSolidLimit_child_pair_dist (k : Bool) (j : Fin 49) (q p : roundSolidCylinder) :
    dist (roundSolidLimit k (roundSolidSourceChild j q)) (roundSolidLimit k (roundSolidSourceChild j p))=
      if roundPrototypeStraight k j then dist (roundSolidLimit false q) (roundSolidLimit false p)/7
      else dist (roundSolidLimit true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q))
        (roundSolidLimit true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) p))/7 := by
  rw [roundSolidLimit_sourceChild,roundSolidLimit_sourceChild]
  unfold roundSolidChildLimit
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true,roundPrototypeChild_dist,quarterInput_dist]
  · simp only [hs,ite_false,roundPrototypeChild_dist]

 theorem roundSolidLimit_bottom_first_distance (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidLimit k (roundSolidSourceChild 0 q))
      (roundSolidLimit k (roundSolidBottom (roundSolidSourceChild 0 q)))=
      dist (roundSolidLimit false q) (roundSolidLimit false (roundSolidBottom q))/7 := by
  rw [roundSolidBottom_sourceChild_first,roundSolidLimit_child_pair_dist,
    if_pos (roundPrototypeStraight_endpoints k).1]

 theorem roundSolidLimit_top_last_distance (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidLimit k (roundSolidSourceChild 48 q))
      (roundSolidLimit k (roundSolidTop (roundSolidSourceChild 48 q)))=
      dist (roundSolidLimit false q) (roundSolidLimit false (roundSolidTop q))/7 := by
  rw [roundSolidTop_sourceChild_last,roundSolidLimit_child_pair_dist,
    if_pos (roundPrototypeStraight_endpoints k).2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidBottom_sourceChild_first
#print axioms RicciVerification.Grushin.Wu.roundSolidTop_sourceChild_last
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_child_pair_dist
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_bottom_first_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_top_last_distance
