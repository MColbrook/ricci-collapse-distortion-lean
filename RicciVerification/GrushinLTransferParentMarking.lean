module

public import RicciVerification.GrushinLTransferParentHomeomorph
public import RicciVerification.GrushinGraphPushHomeomorph

/-! Actual pointwise parent-boundary and lower-collar identities for the
explicit I/L transfer. The whole parent frontier agrees with the canonical
bend. On the first24 complete enlarged collars it is identity. Same-label
tube transfer is a later real-coordinate bridge, not an assumption here. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lMarkedParentHomeomorph lTransferReparamPoint lTransferReparamHeight

 theorem lTransferReparamHeight_on_lateral {q : UnitSpace} (hq : q∈iBlock) (hl : |q 0|=3 ∨ |q 1|=3) :
    lTransferReparamHeight (q 0) (q 1) (q 2)=q 2 := by
  by_cases hz : q 2≤7/2
  · rw [lTransferReparamHeight_below (q 0) hq.2.1 hz]
    exact lTransferLowerReparam_on_lateral hq hl
  · have hz' : (7/2 : ℝ)≤q 2 := (lt_of_not_ge hz).le
    rw [lTransferReparamHeight_above (q 0) hq.2.1 hz']
    let p : UnitSpace := stripPoint (q 0) (q 1) (7-q 2)
    have hp : p∈iBlock := ⟨hq.1,hq.2.1,by change (7 : ℝ)-q 2∈Icc (0 : ℝ) 7;constructor <;> linarith only [hq.2.2.1,hq.2.2.2]⟩
    have hpl : |p 0|=3 ∨ |p 1|=3 := hl
    have he := lTransferLowerReparam_on_lateral hp hpl
    change lTransferLowerReparam (q 0) (q 1) (7-q 2)=7-q 2 at he
    rw [he]
    ring

 theorem lTransferReparamPoint_fix_lateral {q : UnitSpace} (hq : q∈iBlock) (hl : |q 0|=3 ∨ |q 1|=3) :
    lTransferReparamPoint q=q := by
  unfold lTransferReparamPoint
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact lTransferReparamHeight_on_lateral hq hl

 theorem lTransferReparamPoint_fix_cap {q : UnitSpace} (hq : q∈iBlock) (hz : q 2=0 ∨ q 2=7) :
    lTransferReparamPoint q=q := by
  unfold lTransferReparamPoint
  ext j
  fin_cases j
  · rfl
  · rfl
  · change lTransferReparamHeight (q 0) (q 1) (q 2)=q 2
    rcases hz with h | h
    · rw [h,lTransferReparamHeight_zero (q 0) hq.2.1]
    · rw [h,lTransferReparamHeight_top (q 0) hq.2.1]

 theorem lTransferReparamPoint_fix_frontier (q : iBlock) (hq : (q : UnitSpace)∈frontier iBlock) :
    lTransferReparamPoint (q : UnitSpace)=(q : UnitSpace) := by
  by_cases h0 : |(q : UnitSpace) 0|=3
  · exact lTransferReparamPoint_fix_lateral q.property (Or.inl h0)
  by_cases h1 : |(q : UnitSpace) 1|=3
  · exact lTransferReparamPoint_fix_lateral q.property (Or.inr h1)
  by_cases hz0 : (q : UnitSpace) 2=0
  · exact lTransferReparamPoint_fix_cap q.property (Or.inl hz0)
  by_cases hz7 : (q : UnitSpace) 2=7
  · exact lTransferReparamPoint_fix_cap q.property (Or.inr hz7)
  have hx : |(q : UnitSpace) 0|<3 := (lt_or_eq_of_le (abs_le.mpr q.property.1)).resolve_right h0
  have hy : |(q : UnitSpace) 1|<3 := (lt_or_eq_of_le (abs_le.mpr q.property.2.1)).resolve_right h1
  have hzlo : (0 : ℝ)<(q : UnitSpace) 2 := (lt_or_eq_of_le q.property.2.2.1).resolve_right (Ne.symm hz0)
  have hzhi : (q : UnitSpace) 2<7 := (lt_or_eq_of_le q.property.2.2.2).resolve_right hz7
  exact False.elim (hq.2 (iBlock_strict_coordinates_mem_interior hx hy hzlo hzhi))

 theorem lMarkedParentHomeomorph_frontier (q : iBlock) (hq : (q : UnitSpace)∈frontier iBlock) :
    (lMarkedParentHomeomorph q : UnitSpace)=lBend (q : UnitSpace) := by
  rw [lMarkedParentHomeomorph_apply,lTransferReparamPoint_fix_frontier q hq]

 theorem lMarkedParentHomeomorph_lower_apply (q : iBlock) (hz : (q : UnitSpace) 2≤7/2) :
    (lMarkedParentHomeomorph q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1)
      (lTransferBlendedLowerHeight ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)) := by
  have hs := lTransferLowerReparam_mem ((q : UnitSpace) 0) q.property.2.1 ⟨q.property.2.2.1,hz⟩
  have ht := lTransferReparamHeight_below ((q : UnitSpace) 0) q.property.2.1 hz
  have hd : (7/2 : ℝ)-(q : UnitSpace) 1≠0 := by linarith only [q.property.2.1.2]
  rw [lMarkedParentHomeomorph_apply]
  unfold lBend lTransferReparamPoint
  rw [ht]
  ext j
  fin_cases j
  · rfl
  · change bendY ((q : UnitSpace) 1)
      (lTransferLowerReparam ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2))=(q : UnitSpace) 1
    unfold bendY
    rw [max_eq_right (sub_nonpos.mpr hs.2)]
    ring
  · change bendZ ((q : UnitSpace) 1)
      (lTransferLowerReparam ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2))=
        lTransferBlendedLowerHeight ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)
    rw [bendZ,min_eq_left hs.2,lTransferLowerReparam,mul_assoc,div_mul_cancel₀ _ hd]
    ring

 theorem lMarkedParentHomeomorph_initial_collar (q : iBlock) (j : Fin 49) (hj : j.val<24)
    (hq : (q : UnitSpace)∈iCollarChild j) : (lMarkedParentHomeomorph q : UnitSpace)=(q : UnitSpace) := by
  have hw := iInitialCollar_wedge j hj hq
  rw [lMarkedParentHomeomorph_lower_apply q (hw.1.trans (by norm_num : (3 : ℝ)≤7/2)),
    lTransferBlendedLowerHeight_initial_collar j hj hq]
  ext k
  fin_cases k <;> rfl

 theorem lTransferReparamPoint_reflection (q : UnitSpace) :
    lTransferReparamPoint (iBlockReflection q)=iBlockReflection (lTransferReparamPoint q) := by
  unfold lTransferReparamPoint iBlockReflection
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact lTransferReparamHeight_reflection (q 0) (q 1) (q 2)

 theorem lMarkedParentPoint_reflection (q : UnitSpace) :
    lBend (lTransferReparamPoint (iBlockReflection q))=
      lBlockReflection (lBend (lTransferReparamPoint q)) := by
  rw [lTransferReparamPoint_reflection,lBend_reflection]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_on_lateral
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_fix_lateral
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_fix_cap
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_fix_frontier
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_frontier
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_lower_apply
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_initial_collar
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_reflection
#print axioms RicciVerification.Grushin.Wu.lMarkedParentPoint_reflection
