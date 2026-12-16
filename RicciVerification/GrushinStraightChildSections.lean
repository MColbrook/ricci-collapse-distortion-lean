module

public import RicciVerification.GrushinPhysicalChildSections
public import RicciVerification.GrushinEuclideanRectangleKernel

/-! Exact physical slices of actual ORIGINAL straight children, with both
source preimage directions. Vertical children give a full square; horizontal
children give a thin rectangle when the full source-height interval is
available. No full-tube localization or center identification is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iOriginalHeightHomeomorph_straightY_level_iff (j : Fin 49)
    (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1)
    {q : UnitSpace} (hq : q∈iBlock) (z : ℝ) :
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iReferenceChildMap j q) 2=z ↔
      q 2+(7/99)*q 1=iChildSectionLevel (99/100) j z := by
  have h := iOriginalHeightHomeomorph_reference_level_iff (δ:=99/100) (by norm_num) (by norm_num) j hq z
  rw [ite_eq_left hj,iReferenceVerticalCoordinate_one j q hc,iOriginalMix_reference_coefficient.1] at h
  exact h

 theorem iOriginalHeightHomeomorph_straightZ_level_iff (j : Fin 49)
    (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2)
    {q : UnitSpace} (hq : q∈iBlock) (z : ℝ) :
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iReferenceChildMap j q) 2=z ↔
      (1+7/99)*q 2=iChildSectionLevel (99/100) j z := by
  have h := iOriginalHeightHomeomorph_reference_level_iff (δ:=99/100) (by norm_num) (by norm_num) j hq z
  rw [ite_eq_left hj,iReferenceVerticalCoordinate_two j q hc,iOriginalMix_reference_coefficient.1,
    show q 2+(7/99)*q 2=(1+7/99)*q 2 by ring] at h
  exact h

 theorem iDeformedChildSection_straightY {r : ℝ} (hr : r≤3) (j : Fin 49)
    (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1) (z : ℝ)
    (hlow : (7/99)*r≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z+(7/99)*r≤7) :
    iDeformedChildSection j r z=iChildPlaneAffine j ''
      referenceSectionRectangle r ((7/99)*r) (iChildSectionLevel (99/100) j z) := by
  ext v
  rw [iDeformedChildSection_mem_iff]
  constructor
  · rintro ⟨q,hq,hx,hz⟩
    have hl := (iOriginalHeightHomeomorph_straightY_level_iff j hj hc (referenceChildLabelBox_subset hr hq) z).1 hz
    have he : q 2-iChildSectionLevel (99/100) j z=-(7/99)*q 1 := by linarith only [hl]
    have hp : iReferencePlaneDrop j q∈referenceSectionRectangle r ((7/99)*r) (iChildSectionLevel (99/100) j z) := by
      have hdrop : iReferencePlaneDrop j q=referenceBendPlane (q 0,q 2) := by
        ext d
        fin_cases d <;> simp [iReferencePlaneDrop,hc,referenceBendPlane]
      rw [hdrop]
      change |q 0|≤r ∧ |q 2-iChildSectionLevel (99/100) j z|≤(7/99)*r
      refine ⟨hq.1,?_⟩
      rw [he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ)<7/99)]
      exact mul_le_mul_of_nonneg_left hq.2.1 (by norm_num)
    have hxy := iChildPlaneAffine_projection j q
    have hx' : crossCoordinates (iChildMap j q)=v := by
      simpa only [iReferenceChildMap,ite_eq_left hj] using hx
    exact ⟨iReferencePlaneDrop j q,hp,hxy.trans hx'⟩
  · rintro ⟨p,hp,rfl⟩
    let level := iChildSectionLevel (99/100) j z
    let a := (level-p 1)/(7/99)
    have ha : |a|≤r := by
      change |(level-p 1)/(7/99)|≤r
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<7/99),abs_sub_comm]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ)<7/99)).2
      exact hp.2.trans_eq (mul_comm (7/99) r)
    have ht : p 1∈Icc (0 : ℝ) 7 :=
      ⟨by linarith only [(abs_le.mp hp.2).1,hlow],by linarith only [(abs_le.mp hp.2).2,hhigh]⟩
    let q := stripPoint (p 0) a (p 1)
    have hq : q∈referenceChildLabelBox r := ⟨hp.1,ha,ht⟩
    have hd : iReferencePlaneDrop j q=p := by
      ext d
      fin_cases d <;> simp [iReferencePlaneDrop,hc,q,stripPoint]
    have hxy := iChildPlaneAffine_projection j q
    rw [hd] at hxy
    refine ⟨q,hq,?_,?_⟩
    · simpa only [iReferenceChildMap,ite_eq_left hj] using hxy.symm
    · apply (iOriginalHeightHomeomorph_straightY_level_iff j hj hc (referenceChildLabelBox_subset hr hq) z).2
      change p 1+(7/99)*((level-p 1)/(7/99))=level
      field_simp <;> ring

 theorem iDeformedChildSection_straightZ {r : ℝ} (hr : r≤3) (j : Fin 49)
    (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2) (z : ℝ)
    (hlow : 0≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z≤7*(1+7/99)) :
    iDeformedChildSection j r z=iChildPlaneAffine j '' referenceSectionRectangle r r 0 := by
  ext v
  rw [iDeformedChildSection_mem_iff]
  constructor
  · rintro ⟨q,hq,hx,hz⟩
    have hp : iReferencePlaneDrop j q∈referenceSectionRectangle r r 0 := by
      have hdrop : iReferencePlaneDrop j q=referenceBendPlane (q 0,q 1) := by
        ext d
        fin_cases d <;> simp [iReferencePlaneDrop,hc,referenceBendPlane]
      rw [hdrop]
      change |q 0|≤r ∧ |q 1-0|≤r
      simpa only [sub_zero] using ⟨hq.1,hq.2.1⟩
    have hx' : crossCoordinates (iChildMap j q)=v := by
      simpa only [iReferenceChildMap,ite_eq_left hj] using hx
    exact ⟨iReferencePlaneDrop j q,hp,(iChildPlaneAffine_projection j q).trans hx'⟩
  · rintro ⟨p,hp,rfl⟩
    let level := iChildSectionLevel (99/100) j z
    let t := level/(1+7/99)
    have ht : t∈Icc (0 : ℝ) 7 := by
      change level/(1+7/99)∈Icc (0 : ℝ) 7
      exact ⟨div_nonneg hlow (by norm_num),(div_le_iff₀ (by norm_num : (0 : ℝ)<1+7/99)).2 hhigh⟩
    let q := stripPoint (p 0) (p 1) t
    have hq : q∈referenceChildLabelBox r :=
      ⟨hp.1,by change |p 1|≤r;simpa only [sub_zero] using hp.2,ht⟩
    have hd : iReferencePlaneDrop j q=p := by
      ext d
      fin_cases d <;> simp [iReferencePlaneDrop,hc,q,stripPoint]
    have hxy := iChildPlaneAffine_projection j q
    rw [hd] at hxy
    refine ⟨q,hq,?_,?_⟩
    · simpa only [iReferenceChildMap,ite_eq_left hj] using hxy.symm
    · apply (iOriginalHeightHomeomorph_straightZ_level_iff j hj hc (referenceChildLabelBox_subset hr hq) z).2
      change (1+7/99)*(level/(1+7/99))=level
      field_simp <;> ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_straightY_level_iff
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_straightZ_level_iff
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_straightY
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_straightZ
