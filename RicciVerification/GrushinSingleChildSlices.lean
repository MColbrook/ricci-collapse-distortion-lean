module

public import RicciVerification.GrushinReferenceLabelSquares
public import RicciVerification.GrushinFaceHeightLocalization
public import RicciVerification.GrushinHorizontalAxisIdentification

/-! Whole original slices in a single actual child, with the physical
height margins that force source-strip localization. The actual global
zero-label source preimage is obtained from the constructed fibre chart.
No child model center, kernel or exhaustive height classification is
assumed. Closed seams and both source preimage directions are retained. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iChildEntryFace (j : Fin 49) : Fin 50 := ⟨j.val,by omega⟩
 def iChildExitFace (j : Fin 49) : Fin 50 := ⟨j.val+1,by omega⟩

 def horizontalAxisParameter (z : HorizontalLevel) : parameterCylinder :=
    (iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num)).symm
      (horizontalSourceAt zeroLabelParameter z)

 theorem horizontalAxisParameter_cross (z : HorizontalLevel) :
    crossCoordinates (horizontalAxisParameter z : UnitSpace)=0 := by
  have h := iMixedFibreChart_inverse_cross (δ:=99/100) (by norm_num) (by norm_num)
    (horizontalSourceAt zeroLabelParameter z)
  exact h.trans (by ext d;fin_cases d <;> rfl)

 theorem horizontalAxisParameter_height (z : HorizontalLevel) :
    iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (horizontalAxisParameter z)=(z : ℝ) := by
  have h := iMixedFibreChart_inverse_height (δ:=99/100) (by norm_num) (by norm_num)
    (horizontalSourceAt zeroLabelParameter z)
  change iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (horizontalAxisParameter z)=
    (7*(z : ℝ))/7 at h
  exact h.trans (by ring)

 theorem horizontalAxisParameter_mem_label {r : ℝ} (hr : 0≤r) (z : HorizontalLevel) :
    horizontalAxisParameter z∈horizontalLabelDomain r := by
  have h := horizontalAxisParameter_cross z
  have h0 := congrArg (fun x : CrossSpace => x 0) h
  have h1 := congrArg (fun x : CrossSpace => x 1) h
  change (horizontalAxisParameter z : UnitSpace) 0=0 at h0
  change (horizontalAxisParameter z : UnitSpace) 1=0 at h1
  change |(horizontalAxisParameter z : UnitSpace) 0|≤r ∧ |(horizontalAxisParameter z : UnitSpace) 1|≤r
  simp only [h0,h1,abs_zero]
  exact ⟨hr,hr⟩

 theorem horizontalAxisParameter_lift (z : HorizontalLevel) :
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iClosedStripSystem.gluedHomeomorph (horizontalAxisParameter z))=
      joinCrossHeight (originalHorizontalPoint zeroLabelParameter z) z := by
  have h := horizontalAxisParameter_cross z
  have h0 := congrArg (fun x : CrossSpace => x 0) h
  have h1 := congrArg (fun x : CrossSpace => x 1) h
  exact originalHorizontalPoint_zero_lift_parameter (horizontalAxisParameter z) z h0 h1
    (horizontalAxisParameter_height z)

 theorem uncenteredOriginalHorizontalSection_eq_child_of_localization {r : ℝ} (hr : r≤3/7)
    (z : HorizontalLevel) (j : Fin 49)
    (hloc : ∀q : parameterCylinder,q∈horizontalLabelDomain r →
      iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) →
      (q : UnitSpace)∈parameterStrip j) :
    uncenteredOriginalHorizontalSection r z=iDeformedChildSection j (7*r) z := by
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨q,hq,he⟩ := (uncenteredOriginalHorizontalSection_slice_iff r z v).1 hv
    have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) := by
      have hh := congrArg (fun x : UnitSpace => x 2) he
      exact hh
    have hstrip := hloc q hq hg
    let Q := quarterInput (iChildTwist j) (stripToSource j (q : UnitSpace))
    have hQ : Q∈referenceChildLabelBox (7*r) := by
      apply (quarterInput_referenceChildLabelBox_iff (iChildTwist j) (stripToSource j (q : UnitSpace)) (7*r)).2
      change |7*(q : UnitSpace) 0|≤7*r ∧ |7*(q : UnitSpace) 1|≤7*r ∧
        7*((q : UnitSpace) 2-(j.val : ℝ))∈Icc (0 : ℝ) 7
      refine ⟨?_,?_,⟨?_,?_⟩⟩
      · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)]
        exact mul_le_mul_of_nonneg_left hq.1 (by norm_num)
      · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)]
        exact mul_le_mul_of_nonneg_left hq.2 (by norm_num)
      · linarith [hstrip.2.2.1]
      · linarith [hstrip.2.2.2]
    have href : iReferenceChildMap j Q=(iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
      change iStripMap j (q : UnitSpace)=(iClosedStripSystem.gluedHomeomorph q : UnitSpace)
      exact (iClosedStripSystem_glued_apply j q hstrip).symm
    apply (iDeformedChildSection_mem_iff j (7*r) z v).2
    refine ⟨Q,hQ,?_,?_⟩
    · rw [href]
      have hx := congrArg crossCoordinates he
      rw [iOriginalHeightHomeomorph_cross,crossCoordinates_joinCrossHeight] at hx
      exact hx
    · rw [href]
      exact hg
  · intro v hv
    rw [uncenteredOriginalHorizontalSection_eq_iUnion_children hr]
    exact mem_iUnion.mpr ⟨j,hv⟩

 theorem iMixedParameterHeight_between_child_face_bands (q : parameterCylinder) (j : Fin 49)
    {r : ℝ} (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r)
    (hlow : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)+r/100≤
      iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q)
    (hhigh : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q≤
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-r/100) :
    (q : UnitSpace)∈parameterStrip j := by
  have ht := iMixedParameterHeight_parameter_between_faces (δ:=99/100) (by norm_num) (by norm_num)
    q (iChildEntryFace j) (iChildExitFace j) ha hb
    (by simpa only [show (1-(99/100 : ℝ))*r=r/100 by ring] using hlow)
    (by simpa only [show (1-(99/100 : ℝ))*r=r/100 by ring] using hhigh)
  refine ⟨q.property.1,q.property.2.1,?_⟩
  simpa only [iChildEntryFace,iChildExitFace,Nat.cast_add,Nat.cast_one] using ht

 theorem uncenteredOriginalHorizontalSection_eq_child_between_bands {r : ℝ} (hr : r≤3/7)
    (z : HorizontalLevel) (j : Fin 49)
    (hlow : iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)+r/100≤(z : ℝ))
    (hhigh : (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-r/100) :
    uncenteredOriginalHorizontalSection r z=iDeformedChildSection j (7*r) z := by
  apply uncenteredOriginalHorizontalSection_eq_child_of_localization hr z j
  intro q hq hg
  apply iMixedParameterHeight_between_child_face_bands q j hq.1 hq.2
  · rw [hg]
    exact hlow
  · rw [hg]
    exact hhigh

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalAxisParameter_cross
#print axioms RicciVerification.Grushin.Wu.horizontalAxisParameter_height
#print axioms RicciVerification.Grushin.Wu.horizontalAxisParameter_mem_label
#print axioms RicciVerification.Grushin.Wu.horizontalAxisParameter_lift
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_eq_child_of_localization
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_between_child_face_bands
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_eq_child_between_bands
