module

public import RicciVerification.GrushinSingleChildSlices
public import RicciVerification.GrushinPhysicalChildKernel

/-! Model centers of actual single-child slices are the SAME global
zero-label axis. A source preimage at the prescribed physical height is
constructed by the true inverse fibre chart; only its actual closed-strip
location is required. No model-axis existence or time7z is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem horizontalAxisParameter_reference_witness (j : Fin 49) (z : HorizontalLevel)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    ∃t : ℝ,t∈Icc (0 : ℝ) 7 ∧
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iReferenceChildMap j (stripPoint 0 0 t)) 2=(z : ℝ) ∧
      originalHorizontalPoint zeroLabelParameter z=
        iChildPlaneAffine j (iReferencePlaneDrop j (if UnitStraight iCoreVertices j then stripPoint 0 0 t
          else lBend (stripPoint 0 0 t))) := by
  let q := horizontalAxisParameter z
  have hz := horizontalAxisParameter_cross z
  have h0 := congrArg (fun x : CrossSpace => x 0) hz
  have h1 := congrArg (fun x : CrossSpace => x 1) hz
  change (q : UnitSpace) 0=0 at h0
  change (q : UnitSpace) 1=0 at h1
  let Q := quarterInput (iChildTwist j) (stripToSource j (q : UnitSpace))
  have hl : |Q 0|≤0 ∧ |Q 1|≤0 := by
    apply (quarterInput_labelSquare_iff (iChildTwist j) (stripToSource j (q : UnitSpace)) 0).2
    change |7*(q : UnitSpace) 0|≤0 ∧ |7*(q : UnitSpace) 1|≤0
    rw [h0,h1]
    norm_num
  have hQ0 : Q 0=0 := abs_eq_zero.mp (le_antisymm hl.1 (abs_nonneg _))
  have hQ1 : Q 1=0 := abs_eq_zero.mp (le_antisymm hl.2 (abs_nonneg _))
  have ht : Q 2∈Icc (0 : ℝ) 7 := by
    change 7*((q : UnitSpace) 2-(j.val : ℝ))∈Icc (0 : ℝ) 7
    exact ⟨by linarith [hstrip.2.2.1],by linarith [hstrip.2.2.2]⟩
  have hQeq : Q=stripPoint 0 0 (Q 2) := by
    ext d
    fin_cases d
    · exact hQ0
    · exact hQ1
    · rfl
  have href : iReferenceChildMap j Q=(iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
    change iStripMap j (q : UnitSpace)=(iClosedStripSystem.gluedHomeomorph q : UnitSpace)
    exact (iClosedStripSystem_glued_apply j q hstrip).symm
  have he : iReferenceChildMap j (stripPoint 0 0 (Q 2))=(iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
    rw [←hQeq]
    exact href
  refine ⟨Q 2,ht,?_,?_⟩
  · rw [he]
    exact horizontalAxisParameter_height z
  · have hc := congrArg crossCoordinates (horizontalAxisParameter_lift z)
    rw [iOriginalHeightHomeomorph_cross,crossCoordinates_joinCrossHeight] at hc
    exact hc.symm.trans ((congrArg crossCoordinates he).symm.trans
      (iChildPlaneAffine_projection j (if UnitStraight iCoreVertices j then stripPoint 0 0 (Q 2)
        else lBend (stripPoint 0 0 (Q 2)))).symm)

 theorem bendY_zero_of_verticalZHeight {μ t level : ℝ} (hμ : 0≤μ)
    (he : t+μ*bendZ 0 t=level) :
    bendY 0 t=7/2-verticalSectionCoordinate μ 0 (7+μ*(7/2)-level) := by
  have hr : verticalMixedHeight μ 0 (7-t)=7+μ*(7/2)-level := by
    unfold verticalMixedHeight
    rw [(bend_reflection 0 t).1]
    nlinarith only [he]
  have hz := bendZ_of_verticalMixedHeight hμ (by norm_num : (0 : ℝ)≤7/2) hr
  rw [(bend_reflection 0 t).2] at hz
  linarith only [hz]

 theorem originalHorizontalPoint_zero_child_verticalY (j : Fin 49) (z : HorizontalLevel)
    (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j
      (referenceBendPlane (0,verticalSectionCoordinate (7/99) 0 (iChildSectionLevel (99/100) j z))) := by
  obtain ⟨t,ht,hg,ha⟩ := horizontalAxisParameter_reference_witness j z hstrip
  have hq : stripPoint 0 0 t∈iBlock := ⟨by norm_num [stripPoint],by norm_num [stripPoint],ht⟩
  have hg' : iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iChildMap j (lBend (stripPoint 0 0 t))) 2=(z : ℝ) := by
    simpa only [iReferenceChildMap,ite_eq_right hj] using hg
  have hl := (iOriginalHeightHomeomorph_bent_verticalY_level_iff (δ:=99/100) (by norm_num)
    (by norm_num) j hj hc hq z).1 hg'
  rw [iOriginalMix_reference_coefficient.1] at hl
  have hb : bendZ 0 t=verticalSectionCoordinate (7/99) 0 (iChildSectionLevel (99/100) j z) :=
    bendZ_of_verticalMixedHeight (by norm_num) (by norm_num) hl
  rw [ite_eq_right hj,iReferencePlaneDrop_bend_verticalY j hc] at ha
  change originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j (referenceBendPlane (0,bendZ 0 t)) at ha
  rw [hb] at ha
  exact ha

 theorem originalHorizontalPoint_zero_child_verticalZ (j : Fin 49) (z : HorizontalLevel)
    (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j
      (referenceBendPlane (referenceVerticalZAxis (7/99) (iChildSectionLevel (99/100) j z))) := by
  obtain ⟨t,ht,hg,ha⟩ := horizontalAxisParameter_reference_witness j z hstrip
  have hq : stripPoint 0 0 t∈iBlock := ⟨by norm_num [stripPoint],by norm_num [stripPoint],ht⟩
  have hg' : iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iChildMap j (lBend (stripPoint 0 0 t))) 2=(z : ℝ) := by
    simpa only [iReferenceChildMap,ite_eq_right hj] using hg
  have hl := (iOriginalHeightHomeomorph_bent_verticalZ_level_iff (δ:=99/100) (by norm_num)
    (by norm_num) j hj hc hq z).1 hg'
  rw [iOriginalMix_reference_coefficient.1] at hl
  have hb := bendY_zero_of_verticalZHeight (t:=t) (by norm_num : (0 : ℝ)≤7/99) hl
  rw [ite_eq_right hj,iReferencePlaneDrop_bend_verticalZ j hc] at ha
  change originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j (referenceBendPlane (0,bendY 0 t)) at ha
  rw [hb] at ha
  exact ha

 theorem originalHorizontalPoint_zero_child_verticalX (j : Fin 49) (z : HorizontalLevel)
    (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=0)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j
      (referenceBendPlane (referenceAxisPoint (iChildSectionLevel (99/100) j z))) := by
  obtain ⟨t,ht,hg,ha⟩ := horizontalAxisParameter_reference_witness j z hstrip
  have hq : stripPoint 0 0 t∈iBlock := ⟨by norm_num [stripPoint],by norm_num [stripPoint],ht⟩
  have hg' : iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iChildMap j (lBend (stripPoint 0 0 t))) 2=(z : ℝ) := by
    simpa only [iReferenceChildMap,ite_eq_right hj] using hg
  have hl := (iOriginalHeightHomeomorph_bent_verticalX_level_iff (δ:=99/100) (by norm_num)
    (by norm_num) j hj hc hq z).1 hg'
  have htL : t=iChildSectionLevel (99/100) j z := by
    change t+(7*(1-(99/100 : ℝ))/(99/100))*(if unitNeg iCoreVertices j 0 then -(0 : ℝ) else 0)=_ at hl
    simpa only [neg_zero,ite_self,mul_zero,add_zero] using hl
  rw [ite_eq_right hj,iReferencePlaneDrop_bend_verticalX j hc] at ha
  change originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j (referenceBendPlane (bendY 0 t,bendZ 0 t)) at ha
  rw [htL] at ha
  exact ha

 theorem originalHorizontalPoint_zero_child_straightY (j : Fin 49) (z : HorizontalLevel)
    (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j
      (referenceBendPlane (0,iChildSectionLevel (99/100) j z)) := by
  obtain ⟨t,ht,hg,ha⟩ := horizontalAxisParameter_reference_witness j z hstrip
  have hq : stripPoint 0 0 t∈iBlock := ⟨by norm_num [stripPoint],by norm_num [stripPoint],ht⟩
  have hl := (iOriginalHeightHomeomorph_reference_level_iff (δ:=99/100) (by norm_num)
    (by norm_num) j hq z).1 hg
  rw [ite_eq_left hj,iReferenceVerticalCoordinate_one j _ hc] at hl
  have htL : t=iChildSectionLevel (99/100) j z := by
    change t+(7*(1-(99/100 : ℝ))/(99/100))*0=_ at hl
    simpa only [mul_zero,add_zero] using hl
  rw [ite_eq_left hj] at ha
  have hd : iReferencePlaneDrop j (stripPoint 0 0 t)=referenceBendPlane (0,t) := by
    ext d
    fin_cases d <;> simp [iReferencePlaneDrop,hc,referenceBendPlane,stripPoint]
  rw [hd,htL] at ha
  exact ha

 theorem originalHorizontalPoint_zero_child_straightZ (j : Fin 49) (z : HorizontalLevel)
    (hj : UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    originalHorizontalPoint zeroLabelParameter z=iChildPlaneAffine j (referenceBendPlane (0,0)) := by
  obtain ⟨t,ht,hg,ha⟩ := horizontalAxisParameter_reference_witness j z hstrip
  rw [ite_eq_left hj] at ha
  have hd : iReferencePlaneDrop j (stripPoint 0 0 t)=referenceBendPlane (0,0) := by
    ext d
    fin_cases d <;> simp [iReferencePlaneDrop,hc,referenceBendPlane,stripPoint]
  rw [hd] at ha
  exact ha

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalAxisParameter_reference_witness
#print axioms RicciVerification.Grushin.Wu.bendY_zero_of_verticalZHeight
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_child_verticalY
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_child_verticalZ
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_child_verticalX
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_child_straightY
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_child_straightZ
