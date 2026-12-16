module

public import RicciVerification.GrushinCenteredPointBounds

/-! A joint metric interface for horizontal square charts at different
widths and physical heights. Its labels are arbitrary points of the two
squares; no boundary homeomorphism needs to be reduced to use the bound. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem horizontalSquarePoint_joint_between {r s : ℝ} (hr : r≤3/7) (hs : s≤3/7)
    (z w : HorizontalLevel) (p : referenceSectionRectangle r r 0)
    (q : referenceSectionRectangle s s 0) :
    dist (horizontalSquarePoint hr z p) (horizontalSquarePoint hs w q)≤
      40000000*dist (p : CrossSpace) (q : CrossSpace)+560000000*dist z w := by
  have h := centeredOriginalHorizontalPoint_joint
    (horizontalSquareParameter hr p) (horizontalSquareParameter hs q) z w
  rw [horizontalSquareParameter_dist_between] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_joint_between
