module

public import RicciVerification.GrushinSquareDirectionBounds

/-! True metric bounds for centered horizontal points with ARBITRARY
original cylinder labels, and isometry between square embeddings even at
different square widths. The boundary-label application can use these
interfaces without reducing its internal homeomorphism data. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem centeredOriginalHorizontalPoint_joint (p q : parameterCylinder) (z w : HorizontalLevel) :
    dist (originalHorizontalPoint p z-originalHorizontalPoint zeroLabelParameter z)
      (originalHorizontalPoint q w-originalHorizontalPoint zeroLabelParameter w)≤
      40000000*dist p q+560000000*dist z w := by
  have hf := (originalHorizontalPoint_label_lipschitz z).dist_le_mul p q
  have hh := originalHorizontalPoint_height_bound q z w
  have ha := originalHorizontalPoint_height_bound zeroLabelParameter z w
  rw [dist_eq_norm] at hf hh ha
  rw [dist_eq_norm]
  rw [show (originalHorizontalPoint p z-originalHorizontalPoint zeroLabelParameter z)-
      (originalHorizontalPoint q w-originalHorizontalPoint zeroLabelParameter w)=
      ((originalHorizontalPoint p z-originalHorizontalPoint q z)+
        (originalHorizontalPoint q z-originalHorizontalPoint q w))-
        (originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w) by abel]
  calc
    _ ≤ ‖originalHorizontalPoint p z-originalHorizontalPoint q z‖+
        ‖originalHorizontalPoint q z-originalHorizontalPoint q w‖+
        ‖originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ 40000000*dist p q+280000000*dist z w+280000000*dist z w :=
      add_le_add (add_le_add hf hh) ha
    _ = _ := by ring

 theorem horizontalSquareParameter_dist_between {r s : ℝ} (hr : r≤3/7) (hs : s≤3/7)
    (p : referenceSectionRectangle r r 0) (q : referenceSectionRectangle s s 0) :
    dist (horizontalSquareParameter hr p) (horizontalSquareParameter hs q)=dist (p : CrossSpace) (q : CrossSpace) := by
  change dist (joinCrossHeight (p : CrossSpace) 0) (joinCrossHeight (q : CrossSpace) 0)=_
  exact dist_joinCrossHeight_same_height _ _ _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalPoint_joint
#print axioms RicciVerification.Grushin.Wu.horizontalSquareParameter_dist_between
