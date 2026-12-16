module

public import RicciVerification.GrushinSquarePointFamilyBounds

/-! Joint chart control for an arbitrary height-indexed label family.
This interface keeps all concrete boundary-homeomorphism data outside
metric arithmetic, while still comparing the actual chart values. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem horizontalSquarePoint_label_family_joint
    (R : HorizontalLevel→ℝ) (hR : ∀z,R z≤3/7)
    (L : ∀z : HorizontalLevel,sphere (0 : CrossSpace) 1→ referenceSectionRectangle (R z) (R z) 0)
    (hL : ∀z w x y,dist (L z x : CrossSpace) (L w y : CrossSpace)≤4*dist x y+6*dist z w)
    (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (horizontalSquarePoint (hR z) z (L z x)) (horizontalSquarePoint (hR w) w (L w y))≤
      160000000*dist x y+800000000*dist z w := by
  have h := horizontalSquarePoint_joint_between (hR z) (hR w) z w (L z x) (L w y)
  have hm := mul_le_mul_of_nonneg_left (hL z w x y) (by norm_num : (0 : ℝ)≤40000000)
  calc
    _ ≤ 40000000*dist (L z x : CrossSpace) (L w y : CrossSpace)+560000000*dist z w := h
    _ ≤ 40000000*(4*dist x y+6*dist z w)+560000000*dist z w := add_le_add hm (le_refl _)
    _ = _ := by ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalSquarePoint_label_family_joint
