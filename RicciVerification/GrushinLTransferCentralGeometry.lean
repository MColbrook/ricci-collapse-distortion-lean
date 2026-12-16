module

public import RicciVerification.GrushinLTransferInitialPieces

/-! Real geometry of the ORIGINAL central child, including physical X
center-1. The exact integer box is scaled by14. These whole-set bounds pay
the actual cutoff and central transfer formula, including every corner. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iCentralChild_coordinates {q : UnitSpace} (hq : q∈iChildBlock 24) :
    |q 0+1|≤(3/7 : ℝ) ∧ |q 1|≤(3/7 : ℝ) ∧ q 2∈Icc (3 : ℝ) 4 := by
  rw [iChildBlock_eq_boxes] at hq
  obtain ⟨a,ha⟩ : ∃a : Fin 2,q∈scaledIntegerBox 14 (iChildBox 24 a) := by
    rcases hq with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  rw [(source_i_central_child_box a 0).1,(source_i_central_child_box a 0).2] at h0
  rw [(source_i_central_child_box a 1).1,(source_i_central_child_box a 1).2] at h1
  rw [(source_i_central_child_box a 2).1,(source_i_central_child_box a 2).2] at h2
  norm_num at h0 h1 h2
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

 theorem lTransferBlendWeight_on_central_child {q : UnitSpace} (hq : q∈iChildBlock 24) :
    lTransferBlendWeight (q 0) (q 1)=1 := by
  have h := iCentralChild_coordinates hq
  have hx := abs_le.mp h.1
  apply lTransferBlendWeight_one
  · apply abs_le.mpr
    constructor <;> linarith only [hx.1,hx.2]
  · exact h.2.1.trans (by norm_num : (3/7 : ℝ)≤8/3)

 theorem lTransferBlendedLowerHeight_on_central_child {q : UnitSpace} (hq : q∈iChildBlock 24) :
    lTransferBlendedLowerHeight (q 0) (q 1) (q 2)=3+(1-2*(q 1))*(q 2-3) := by
  have h := iCentralChild_coordinates hq
  have hy := abs_le.mp h.2.1
  simp only [lTransferBlendedLowerHeight,lTransferBlendWeight_on_central_child hq,
    sub_self,zero_mul,zero_add,one_mul]
  exact lTransferLowerHeight_central (by linarith only [hy.2]) h.2.2.1

 theorem lMarkedParentHomeomorph_central_lower (q : iBlock) (hq : (q : UnitSpace)∈iChildBlock 24)
    (hz : (q : UnitSpace) 2≤7/2) :
    (lMarkedParentHomeomorph q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1)
      (3+(1-2*((q : UnitSpace) 1))*((q : UnitSpace) 2-3)) := by
  rw [lMarkedParentHomeomorph_lower_apply q hz,lTransferBlendedLowerHeight_on_central_child hq]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iCentralChild_coordinates
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_on_central_child
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_on_central_child
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_central_lower
