module

public import RicciVerification.GrushinRoundPrototypeData

/-! The ACTUAL coupled I/L refinement on the full solid round cylinder.
Straight children rotate the I output in target reference coordinates;
bent children evaluate the L function at the source quarter turn. The two
orders are not equated. Uniform output errors contract by EXACTLY1/7,
and actual parent containment is preserved. No continuity or embedding
of the still-unconstructed limit is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

abbrev RoundSolidFamily := Bool → roundSolidCylinder → UnitSpace

 def roundSolidRefine (F : RoundSolidFamily) (k : Bool) (q : roundSolidCylinder) : UnitSpace := by
  classical
  exact if hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ then
    roundPrototypeShell k (roundSolidAsAnnulus q hq)
  else
    let p := roundSolidChildPreimage q (le_of_not_ge hq)
    let j := roundHeightCell (roundSolidLevel q)
    let t := roundPrototypeTwist k j
    roundPrototypeChild k j (if roundPrototypeStraight k j then quarterInput t (F false p)
      else F true (quarterRoundSolidHomeomorph t p))

 theorem roundSolidRefine_leaf (F : RoundSolidFamily) (k : Bool) (q : roundSolidCylinder)
    (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    roundSolidRefine F k q=roundPrototypeShell k (roundSolidAsAnnulus q hr) := by
  simp only [roundSolidRefine,dif_pos hr]

 theorem roundSolidRefine_inner (F : RoundSolidFamily) (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ)) :
    roundSolidRefine F k q=
      roundPrototypeChild k (roundHeightCell (roundSolidLevel q))
        (if roundPrototypeStraight k (roundHeightCell (roundSolidLevel q)) then
          quarterInput (roundPrototypeTwist k (roundHeightCell (roundSolidLevel q)))
            (F false (roundSolidChildPreimage q hr.le))
         else F true (quarterRoundSolidHomeomorph (roundPrototypeTwist k (roundHeightCell (roundSolidLevel q)))
            (roundSolidChildPreimage q hr.le))) := by
  classical
  simp only [roundSolidRefine,dif_neg (not_le_of_gt hr)]

 theorem roundSolidRefine_uniform_contraction {F G : RoundSolidFamily} {M : ℝ} (hM : 0≤M)
    (h : ∀(k : Bool)(q : roundSolidCylinder),dist (F k q) (G k q)≤M)
    (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidRefine F k q) (roundSolidRefine G k q)≤M/7 := by
  classical
  by_cases hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
  · rw [roundSolidRefine_leaf F k q hr,roundSolidRefine_leaf G k q hr,dist_self]
    exact div_nonneg hM (by norm_num)
  · have hr' : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ) := lt_of_not_ge hr
    rw [roundSolidRefine_inner F k q hr',roundSolidRefine_inner G k q hr',roundPrototypeChild_dist]
    by_cases hs : roundPrototypeStraight k (roundHeightCell (roundSolidLevel q))
    · simp only [hs,ite_true,quarterInput_dist]
      exact div_le_div_of_nonneg_right (h false _) (by norm_num)
    · simp only [hs,ite_false]
      exact div_le_div_of_nonneg_right (h true _) (by norm_num)

 def RoundSolidFamilyInParents (F : RoundSolidFamily) : Prop :=
    ∀(k : Bool)(q : roundSolidCylinder),F k q∈roundPrototypeParent k

 theorem roundSolidRefine_mem {F : RoundSolidFamily} (hF : RoundSolidFamilyInParents F) :
    RoundSolidFamilyInParents (roundSolidRefine F) := by
  classical
  intro k q
  by_cases hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
  · rw [roundSolidRefine_leaf F k q hr]
    exact roundPrototypeShell_mem k _
  · have hr' : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ) := lt_of_not_ge hr
    rw [roundSolidRefine_inner F k q hr']
    apply roundPrototypeChild_mem
    by_cases hs : roundPrototypeStraight k (roundHeightCell (roundSolidLevel q))
    · simp only [hs,ite_true]
      exact (quarterInput_mem_iBlock_iff _ _).mp (hF false _)
    · simp only [hs,ite_false]
      exact hF true _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidRefine
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_inner
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_uniform_contraction
#print axioms RicciVerification.Grushin.Wu.RoundSolidFamilyInParents
#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_mem
