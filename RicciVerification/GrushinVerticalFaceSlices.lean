module

public import RicciVerification.GrushinChildFaceLevels

/-! At an actual vertical-tangent face, ALL transverse labels have exactly
its zero-label physical height. Strict longitudinal height order therefore
identifies the side of the face without a label error. Together with the
proved near-face localization, this pays actual single-child whole slices
on both sides, including the first and last children. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iMixedParameterHeight_compare_vertical_face {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k : Fin 50) (hk : gridCoord (iIntegerFaceTangent k) 2=1) :
    (iMixedParameterHeight hδ0.le hδ1 q≤ iIntegerFaceHeight hδ0.le hδ1 k ↔ (q : UnitSpace) 2≤(k.val : ℝ)) ∧
    (iIntegerFaceHeight hδ0.le hδ1 k≤ iMixedParameterHeight hδ0.le hδ1 q ↔ (k.val : ℝ)≤(q : UnitSpace) 2) := by
  let p := parameterAtIntegerFace q k
  have he : iMixedParameterHeight hδ0.le hδ1 p=iIntegerFaceHeight hδ0.le hδ1 k :=
    iIntegerFaceHeight_vertical_tangent hδ0.le hδ1 p k rfl hk
  have hc : 0<δ/7 := div_pos hδ0 (by norm_num)
  have hlo (ht : (q : UnitSpace) 2≤(k.val : ℝ)) :
      (δ/7)*((k.val : ℝ)-(q : UnitSpace) 2)≤ iIntegerFaceHeight hδ0.le hδ1 k-iMixedParameterHeight hδ0.le hδ1 q := by
    have hs := iMixedParameterHeight_secant hδ0.le hδ1 (x:=q) (y:=p) rfl rfl ht
    rw [he] at hs
    exact hs
  have hhi (ht : (k.val : ℝ)≤(q : UnitSpace) 2) :
      (δ/7)*((q : UnitSpace) 2-(k.val : ℝ))≤ iMixedParameterHeight hδ0.le hδ1 q-iIntegerFaceHeight hδ0.le hδ1 k := by
    have hs := iMixedParameterHeight_secant hδ0.le hδ1 (x:=p) (y:=q) rfl rfl ht
    rw [he] at hs
    exact hs
  constructor
  · constructor
    · intro hg
      by_contra ht
      have ht' := lt_of_not_ge ht
      have hs := hhi ht'.le
      have hp := mul_pos hc (sub_pos.mpr ht')
      linarith only [hs,hp,hg]
    · intro ht
      have hs := hlo ht
      have hp := mul_nonneg hc.le (sub_nonneg.mpr ht)
      linarith only [hs,hp]
  · constructor
    · intro hg
      by_contra ht
      have ht' := lt_of_not_ge ht
      have hs := hlo ht'.le
      have hp := mul_pos hc (sub_pos.mpr ht')
      linarith only [hs,hp,hg]
    · intro ht
      have hs := hhi ht
      have hp := mul_nonneg hc.le (sub_nonneg.mpr ht)
      linarith only [hs,hp]

 theorem iMixedParameterHeight_near_vertical_entry_mem_strip_99 (q : parameterCylinder) (j : Fin 49)
    {r : ℝ} (hr : r≤3/7) (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r)
    (hk : gridCoord (iIntegerFaceTangent (iChildEntryFace j)) 2=1)
    (hnear : |iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q-
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)|≤r/100)
    (hside : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)≤
      iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q) :
    (q : UnitSpace)∈parameterStrip j := by
  have hl := (iMixedParameterHeight_compare_vertical_face (δ:=99/100) (by norm_num) (by norm_num)
    q (iChildEntryFace j) hk).2.1 hside
  have hn := iMixedParameterHeight_near_face_half_99 q (iChildEntryFace j) hr ha hb hnear
  change (j.val : ℝ)≤(q : UnitSpace) 2 at hl
  change |(q : UnitSpace) 2-(j.val : ℝ)|<1/2 at hn
  exact ⟨q.property.1,q.property.2.1,hl,by linarith only [(abs_lt.mp hn).2]⟩

 theorem iMixedParameterHeight_near_vertical_exit_mem_strip_99 (q : parameterCylinder) (j : Fin 49)
    {r : ℝ} (hr : r≤3/7) (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r)
    (hk : gridCoord (iIntegerFaceTangent (iChildExitFace j)) 2=1)
    (hnear : |iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q-
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)|≤r/100)
    (hside : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q≤
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)) :
    (q : UnitSpace)∈parameterStrip j := by
  have hu := (iMixedParameterHeight_compare_vertical_face (δ:=99/100) (by norm_num) (by norm_num)
    q (iChildExitFace j) hk).1.1 hside
  have hn := iMixedParameterHeight_near_face_half_99 q (iChildExitFace j) hr ha hb hnear
  have hu' : (q : UnitSpace) 2≤(j.val : ℝ)+1 := by
    simpa only [iChildExitFace,Nat.cast_add,Nat.cast_one] using hu
  have hn' : |(q : UnitSpace) 2-((j.val : ℝ)+1)|<1/2 := by
    simpa only [iChildExitFace,Nat.cast_add,Nat.cast_one] using hn
  exact ⟨q.property.1,q.property.2.1,by linarith only [(abs_lt.mp hn').1],hu'⟩

 theorem uncenteredOriginalHorizontalSection_eq_child_near_vertical_entry {r : ℝ} (hr : r≤3/7)
    (z : HorizontalLevel) (j : Fin 49)
    (hk : gridCoord (iIntegerFaceTangent (iChildEntryFace j)) 2=1)
    (hnear : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)|≤r/100)
    (hside : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)≤(z : ℝ)) :
    uncenteredOriginalHorizontalSection r z=iDeformedChildSection j (7*r) z := by
  apply uncenteredOriginalHorizontalSection_eq_child_of_localization hr z j
  intro q hq hg
  apply iMixedParameterHeight_near_vertical_entry_mem_strip_99 q j hr hq.1 hq.2 hk
  · rw [hg]
    exact hnear
  · rw [hg]
    exact hside

 theorem uncenteredOriginalHorizontalSection_eq_child_near_vertical_exit {r : ℝ} (hr : r≤3/7)
    (z : HorizontalLevel) (j : Fin 49)
    (hk : gridCoord (iIntegerFaceTangent (iChildExitFace j)) 2=1)
    (hnear : |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)|≤r/100)
    (hside : (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)) :
    uncenteredOriginalHorizontalSection r z=iDeformedChildSection j (7*r) z := by
  apply uncenteredOriginalHorizontalSection_eq_child_of_localization hr z j
  intro q hq hg
  apply iMixedParameterHeight_near_vertical_exit_mem_strip_99 q j hr hq.1 hq.2 hk
  · rw [hg]
    exact hnear
  · rw [hg]
    exact hside

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_compare_vertical_face
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_near_vertical_entry_mem_strip_99
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_near_vertical_exit_mem_strip_99
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_eq_child_near_vertical_entry
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_eq_child_near_vertical_exit
