module

public import RicciVerification.GrushinPhysicalChildSections
public import RicciVerification.GrushinHorizontalSectionSlices

/-! Exact square-radius and full-union bridges between the ORIGINAL global
label-restricted tube and its actual reference-coordinate children. The
original quarter twists preserve the full square for EVERY real radius.
Both source preimages are retained. The whole literal horizontal slice is
then exactly the finite union of the child slices at reference radius7r.
No common kernel, adjacent-interface geometry or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem quarterInput_labelSquare_iff (k : Fin 4) (q : UnitSpace) (r : ℝ) :
    (|(quarterInput k q) 0|≤r ∧ |(quarterInput k q) 1|≤r) ↔ (|q 0|≤r ∧ |q 1|≤r) := by
  fin_cases k <;> simp [quarterInput,quarterX,quarterY,abs_neg,and_comm]

 theorem quarterInput_referenceChildLabelBox_iff (k : Fin 4) (q : UnitSpace) (r : ℝ) :
    quarterInput k q∈referenceChildLabelBox r ↔ q∈referenceChildLabelBox r := by
  fin_cases k <;> simp [referenceChildLabelBox,quarterInput,quarterX,quarterY,abs_neg,
    and_assoc,and_comm,and_left_comm]

 theorem iReferenceToParameter_left_inverse (j : Fin 49) (q : UnitSpace) :
    iReferenceToParameter j (quarterInput (iChildTwist j) (stripToSource j q))=q := by
  change (stripCoordinateHomeomorph j).symm
    ((quarterHomeomorph (iChildTwist j)).symm
      ((quarterHomeomorph (iChildTwist j)) ((stripCoordinateHomeomorph j) q)))=q
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

 theorem iReferenceToParameter_label_iff (j : Fin 49) (q : UnitSpace) (r : ℝ) :
    (|iReferenceToParameter j q 0|≤r/7 ∧ |iReferenceToParameter j q 1|≤r/7) ↔
      (|q 0|≤r ∧ |q 1|≤r) := by
  have hd (x : ℝ) : |x/7|≤r/7 ↔ |x|≤r := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<7)]
    constructor <;> intro h <;> linarith
  change (|(quarterInput (quarterInverse (iChildTwist j)) q) 0/7|≤r/7 ∧
    |(quarterInput (quarterInverse (iChildTwist j)) q) 1/7|≤r/7) ↔ _
  rw [hd,hd]
  exact quarterInput_labelSquare_iff (quarterInverse (iChildTwist j)) q r

 theorem iReferenceToParameter_box_iff (j : Fin 49) (q : UnitSpace) (r : ℝ) :
    q∈referenceChildLabelBox r ↔
      (|iReferenceToParameter j q 0|≤r/7 ∧ |iReferenceToParameter j q 1|≤r/7) ∧
        iReferenceToParameter j q 2∈Icc (j.val : ℝ) ((j.val : ℝ)+1) := by
  rw [iReferenceToParameter_height,iReferenceToParameter_label_iff]
  have ht : q 2∈Icc (0 : ℝ) 7 ↔
      (j.val : ℝ)+q 2/7∈Icc (j.val : ℝ) ((j.val : ℝ)+1) := by
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  change (|q 0|≤r ∧ |q 1|≤r ∧ q 2∈Icc (0 : ℝ) 7) ↔ _
  rw [←ht]
  exact and_assoc.symm

 theorem deformedOriginalLabelTube_eq_iUnion_children {r : ℝ} (hr : r≤3/7) :
    deformedOriginalLabelTube r=⋃j : Fin 49,
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) ''
        (iReferenceChildMap j '' referenceChildLabelBox (7*r)) := by
  ext v
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hcover : (q : UnitSpace)∈⋃j : Fin 49,parameterStrip j := by
      rw [parameterCylinder_cover]
      exact q.property
    obtain ⟨j,hqstrip⟩ := mem_iUnion.mp hcover
    let Q := quarterInput (iChildTwist j) (stripToSource j (q : UnitSpace))
    have hQ : Q∈referenceChildLabelBox (7*r) := by
      apply (quarterInput_referenceChildLabelBox_iff (iChildTwist j) (stripToSource j (q : UnitSpace)) (7*r)).mpr
      change |7*(q : UnitSpace) 0|≤7*r ∧ |7*(q : UnitSpace) 1|≤7*r ∧
        7*((q : UnitSpace) 2-(j.val : ℝ))∈Icc (0 : ℝ) 7
      refine ⟨?_,?_,?_⟩
      · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)]
        exact mul_le_mul_of_nonneg_left hq.1 (by norm_num)
      · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)]
        exact mul_le_mul_of_nonneg_left hq.2 (by norm_num)
      · exact ⟨by linarith [hqstrip.2.2.1],by linarith [hqstrip.2.2.2]⟩
    have he : iReferenceChildMap j Q=(iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
      change iStripMap j (q : UnitSpace)=(iClosedStripSystem.gluedHomeomorph q : UnitSpace)
      exact (iClosedStripSystem_glued_apply j q hqstrip).symm
    exact mem_iUnion.mpr ⟨j,⟨iReferenceChildMap j Q,⟨Q,hQ,rfl⟩,
      congrArg (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)) he⟩⟩
  · intro hv
    obtain ⟨j,hv⟩ := mem_iUnion.mp hv
    obtain ⟨p,⟨Q,hQ,rfl⟩,rfl⟩ := hv
    have hQblock : Q∈iBlock := referenceChildLabelBox_subset (by linarith : 7*r≤3) hQ
    have hstrip := iReferenceToParameter_mem j hQblock
    let q : parameterCylinder := ⟨iReferenceToParameter j Q,parameterStrip_subset_cylinder j hstrip⟩
    have hlabel := (iReferenceToParameter_label_iff j Q (7*r)).2 ⟨hQ.1,hQ.2.1⟩
    rw [show (7*r)/7=r by ring] at hlabel
    have he : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=iReferenceChildMap j Q := by
      rw [iClosedStripSystem_glued_apply j q hstrip]
      exact iStripMap_referenceToParameter j Q
    exact ⟨q,hlabel,congrArg (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)) he⟩

 theorem uncenteredOriginalHorizontalSection_eq_iUnion_children {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel) :
    uncenteredOriginalHorizontalSection r z=⋃j : Fin 49,iDeformedChildSection j (7*r) z := by
  ext v
  rw [uncenteredOriginalHorizontalSection_slice_iff,deformedOriginalLabelTube_eq_iUnion_children hr]
  simp only [mem_iUnion]
  rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterInput_labelSquare_iff
#print axioms RicciVerification.Grushin.Wu.quarterInput_referenceChildLabelBox_iff
#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_left_inverse
#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_label_iff
#print axioms RicciVerification.Grushin.Wu.iReferenceToParameter_box_iff
#print axioms RicciVerification.Grushin.Wu.deformedOriginalLabelTube_eq_iUnion_children
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_eq_iUnion_children
