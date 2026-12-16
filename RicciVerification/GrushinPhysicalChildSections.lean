module

public import RicciVerification.GrushinMixedReferenceBridge
public import RicciVerification.GrushinChildPlaneSimilarity
public import RicciVerification.GrushinBilinearHorizontalSection
public import RicciVerification.GrushinBilinearVerticalReflection

/-! Literal physical horizontal slices of EACH actual original bent child
are exact affine images of the original reference section models. All
source membership and both preimage directions are paid. The original
quarter twists are already included in the inverse reference bridge.
A possible negative unused-coordinate sign is absorbed by its symmetric
source interval only. No full adjacent-interface classification is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def referenceChildLabelBox (r : ℝ) : Set UnitSpace :=
    {q | |q 0|≤r ∧ |q 1|≤r ∧ q 2∈Icc (0 : ℝ) 7}

 def iDeformedChildSection (j : Fin 49) (r z : ℝ) : Set CrossSpace :=
    {v | joinCrossHeight v z∈iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) ''
      (iReferenceChildMap j '' referenceChildLabelBox r)}

 theorem referenceChildLabelBox_subset {r : ℝ} (hr : r≤3) : referenceChildLabelBox r⊆iBlock := by
  intro q hq
  exact ⟨abs_le.mp (hq.1.trans hr),abs_le.mp (hq.2.1.trans hr),hq.2.2⟩

 theorem iDeformedChildSection_mem_iff (j : Fin 49) (r z : ℝ) (v : CrossSpace) :
    v∈iDeformedChildSection j r z ↔ ∃q∈referenceChildLabelBox r,
      crossCoordinates (iReferenceChildMap j q)=v ∧
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iReferenceChildMap j q) 2=z := by
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,he⟩
    have hx := congrArg crossCoordinates he
    change crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iReferenceChildMap j q))=crossCoordinates (joinCrossHeight v z) at hx
    rw [iOriginalHeightHomeomorph_cross,crossCoordinates_joinCrossHeight] at hx
    exact ⟨q,hq,hx,congrArg (fun p : UnitSpace => p 2) he⟩
  · rintro ⟨q,hq,hx,hz⟩
    refine ⟨iReferenceChildMap j q,⟨q,hq,rfl⟩,?_⟩
    calc
      _ = joinCrossHeight (crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num)
          (by norm_num) (iReferenceChildMap j q)))
        (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iReferenceChildMap j q) 2) :=
        (joinCrossHeight_crossCoordinates _).symm
      _ = _ := by rw [iOriginalHeightHomeomorph_cross,hx,hz]

 theorem iReferencePlaneDrop_bend_verticalY (j : Fin 49) (hc : iPhysicalHeightCode j=1) (q : UnitSpace) :
    iReferencePlaneDrop j (lBend q)=referenceBendPlane (q 0,bendZ (q 1) (q 2)) := by
  ext k
  fin_cases k <;> simp [iReferencePlaneDrop,hc,referenceBendPlane,lBend]

 theorem iReferencePlaneDrop_bend_verticalZ (j : Fin 49) (hc : iPhysicalHeightCode j=2) (q : UnitSpace) :
    iReferencePlaneDrop j (lBend q)=referenceBendPlane (q 0,bendY (q 1) (q 2)) := by
  ext k
  fin_cases k <;> simp [iReferencePlaneDrop,hc,referenceBendPlane,lBend]

 theorem iReferencePlaneDrop_bend_verticalX (j : Fin 49) (hc : iPhysicalHeightCode j=0) (q : UnitSpace) :
    iReferencePlaneDrop j (lBend q)=referenceBendPlane (bendY (q 1) (q 2),bendZ (q 1) (q 2)) := by
  ext k
  fin_cases k <;> simp [iReferencePlaneDrop,hc,referenceBendPlane,lBend]

 theorem iDeformedChildSection_verticalY {r : ℝ} (hr : r≤3) (j : Fin 49)
    (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1) (z : ℝ) :
    iDeformedChildSection j r z=iChildPlaneAffine j ''
      (referenceBendPlane '' referenceVerticalYSection r (7/99) (iChildSectionLevel (99/100) j z)) := by
  ext v
  rw [iDeformedChildSection_mem_iff]
  simp only [iReferenceChildMap,ite_eq_right hj]
  constructor
  · rintro ⟨q,hq,hx,hz⟩
    have hlev := (iOriginalHeightHomeomorph_bent_verticalY_level_iff (δ:=99/100) (by norm_num)
      (by norm_num) j hj hc (referenceChildLabelBox_subset hr hq) z).1 hz
    rw [iOriginalMix_reference_coefficient.1] at hlev
    have hp := iChildPlaneAffine_projection j (lBend q)
    rw [iReferencePlaneDrop_bend_verticalY j hc] at hp
    refine ⟨referenceBendPlane (q 0,bendZ (q 1) (q 2)),?_,?_⟩
    · exact ⟨(q 0,bendZ (q 1) (q 2)),⟨q 0,q 1,q 2,hq.1,hq.2.1,hq.2.2,hlev,rfl⟩,rfl⟩
    · exact hp.trans hx
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨u,a,t,hu,ha,ht,he,rfl⟩ := hp
    let q := stripPoint u a t
    have hq : q∈referenceChildLabelBox r := ⟨hu,ha,ht⟩
    have hxy := iChildPlaneAffine_projection j (lBend q)
    rw [iReferencePlaneDrop_bend_verticalY j hc] at hxy
    refine ⟨q,hq,hxy.symm,?_⟩
    apply (iOriginalHeightHomeomorph_bent_verticalY_level_iff (δ:=99/100) (by norm_num)
      (by norm_num) j hj hc (referenceChildLabelBox_subset hr hq) z).2
    rw [iOriginalMix_reference_coefficient.1]
    exact he

 theorem iDeformedChildSection_verticalZ {r : ℝ} (hr : r≤3) (j : Fin 49)
    (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2) (z : ℝ) :
    iDeformedChildSection j r z=iChildPlaneAffine j ''
      (referenceBendPlane '' referenceVerticalZSection r (7/99) (iChildSectionLevel (99/100) j z)) := by
  ext v
  rw [iDeformedChildSection_mem_iff]
  simp only [iReferenceChildMap,ite_eq_right hj]
  constructor
  · rintro ⟨q,hq,hx,hz⟩
    have hlev := (iOriginalHeightHomeomorph_bent_verticalZ_level_iff (δ:=99/100) (by norm_num)
      (by norm_num) j hj hc (referenceChildLabelBox_subset hr hq) z).1 hz
    rw [iOriginalMix_reference_coefficient.1] at hlev
    have hp := iChildPlaneAffine_projection j (lBend q)
    rw [iReferencePlaneDrop_bend_verticalZ j hc] at hp
    refine ⟨referenceBendPlane (q 0,bendY (q 1) (q 2)),?_,?_⟩
    · exact ⟨(q 0,bendY (q 1) (q 2)),⟨q 0,q 1,q 2,hq.1,hq.2.1,hq.2.2,hlev,rfl⟩,rfl⟩
    · exact hp.trans hx
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨u,a,t,hu,ha,ht,he,rfl⟩ := hp
    let q := stripPoint u a t
    have hq : q∈referenceChildLabelBox r := ⟨hu,ha,ht⟩
    have hxy := iChildPlaneAffine_projection j (lBend q)
    rw [iReferencePlaneDrop_bend_verticalZ j hc] at hxy
    refine ⟨q,hq,hxy.symm,?_⟩
    apply (iOriginalHeightHomeomorph_bent_verticalZ_level_iff (δ:=99/100) (by norm_num)
      (by norm_num) j hj hc (referenceChildLabelBox_subset hr hq) z).2
    rw [iOriginalMix_reference_coefficient.1]
    exact he

 theorem iDeformedChildSection_verticalX {r : ℝ} (hr : r≤3) (j : Fin 49)
    (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=0) (z : ℝ) :
    iDeformedChildSection j r z=iChildPlaneAffine j ''
      (referenceBendPlane '' referenceHorizontalSection r (7/99) (iChildSectionLevel (99/100) j z)) := by
  ext v
  rw [iDeformedChildSection_mem_iff]
  simp only [iReferenceChildMap,ite_eq_right hj]
  constructor
  · rintro ⟨q,hq,hx,hz⟩
    have hlev := (iOriginalHeightHomeomorph_bent_verticalX_level_iff (δ:=99/100) (by norm_num)
      (by norm_num) j hj hc (referenceChildLabelBox_subset hr hq) z).1 hz
    rw [iOriginalMix_reference_coefficient.1] at hlev
    have hp := iChildPlaneAffine_projection j (lBend q)
    rw [iReferencePlaneDrop_bend_verticalX j hc] at hp
    refine ⟨referenceBendPlane (referenceBendPair (q 1,q 2)),?_,?_⟩
    · refine ⟨referenceBendPair (q 1,q 2),?_,rfl⟩
      refine ⟨(if unitNeg iCoreVertices j 0 then -q 0 else q 0),q 1,q 2,?_,hq.2.1,hq.2.2,hlev,rfl⟩
      split_ifs <;> simpa only [abs_neg] using hq.1
    · exact hp.trans hx
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨u,a,t,hu,ha,ht,he,rfl⟩ := hp
    let q := stripPoint (if unitNeg iCoreVertices j 0 then -u else u) a t
    have hq : q∈referenceChildLabelBox r := by
      refine ⟨?_,ha,ht⟩
      change |if unitNeg iCoreVertices j 0 then -u else u|≤r
      split_ifs <;> simpa only [abs_neg] using hu
    have hxy := iChildPlaneAffine_projection j (lBend q)
    rw [iReferencePlaneDrop_bend_verticalX j hc] at hxy
    refine ⟨q,hq,hxy.symm,?_⟩
    apply (iOriginalHeightHomeomorph_bent_verticalX_level_iff (δ:=99/100) (by norm_num)
      (by norm_num) j hj hc (referenceChildLabelBox_subset hr hq) z).2
    rw [iOriginalMix_reference_coefficient.1]
    change t+(7/99)*(if unitNeg iCoreVertices j 0 then
      -(if unitNeg iCoreVertices j 0 then -u else u) else
      (if unitNeg iCoreVertices j 0 then -u else u))=iChildSectionLevel (99/100) j z
    split_ifs <;> simpa only [neg_neg] using he

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceChildLabelBox_subset
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_mem_iff
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneDrop_bend_verticalY
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneDrop_bend_verticalZ
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneDrop_bend_verticalX
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalY
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalZ

#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalX
