module

public import RicciVerification.GrushinTaperWidthScalar

/-! The ACTUAL mixed-height coordinate sends the original source taper
weight to the physical taper weight. Strict fixed-label order at the two
actual separator faces pays the middle regime. Both end-stub linear height
formulas are used with their correct parameter times. No contracted-image
identity or shell is assumed from this scalar bridge. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem collarTaperWeight_first {t : ℝ} (ht : t≤1) : collarTaperWeight t=t := by
  unfold collarTaperWeight
  rw [min_eq_left (by linarith only [ht] : t≤49-t),min_eq_right ht]

 theorem collarTaperWeight_last {t : ℝ} (ht : 48≤t) : collarTaperWeight t=49-t := by
  unfold collarTaperWeight
  rw [min_eq_right (by linarith only [ht] : 49-t≤t),min_eq_right (by linarith only [ht] : 49-t≤1)]

 theorem collarTaperWeight_middle {t : ℝ} (hl : 1≤t) (hu : t≤48) : collarTaperWeight t=1 := by
  unfold collarTaperWeight
  exact min_eq_left (le_min hl (by linarith only [hu]))

 theorem collarTaperWeight_eq_iPhysicalTaperWeight (q : parameterCylinder) :
    collarTaperWeight ((q : UnitSpace) 2)=
      iPhysicalTaperWeight (iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q) := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  by_cases hl : (q : UnitSpace) 2≤1
  · have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=
        iOriginalStubPhysicalHeight*(q : UnitSpace) 2 := by
      simpa only [show (1-6*(99/100 : ℝ)/7)=iOriginalStubPhysicalHeight by norm_num [iOriginalStubPhysicalHeight]] using
        iMixedParameterHeight_first_stub (δ:=99/100) (by norm_num) (by norm_num) q hl
    rw [collarTaperWeight_first hl,iPhysicalTaperWeight_first ((iMixedParameterHeight_first_stub_iff_99 q).2 hl),hg]
    field_simp [hc.ne']
  · by_cases hu : 48≤(q : UnitSpace) 2
    · have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=
          7-iOriginalStubPhysicalHeight*(49-(q : UnitSpace) 2) := by
        simpa only [show (1-6*(99/100 : ℝ)/7)=iOriginalStubPhysicalHeight by norm_num [iOriginalStubPhysicalHeight]] using
          iMixedParameterHeight_last_stub (δ:=99/100) (by norm_num) (by norm_num) q hu
      rw [collarTaperWeight_last hu,iPhysicalTaperWeight_last ((iMixedParameterHeight_last_stub_iff_99 q).2 hu),hg]
      field_simp [hc.ne'] <;> ring
    · have hlow : iOriginalStubPhysicalHeight≤ iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q := by
        rw [←iIntegerFaceHeight_stub_separators_99.1]
        exact (iMixedParameterHeight_compare_vertical_face (δ:=99/100) (by norm_num) (by norm_num)
          q 1 source_i_stub_separator_faces_vertical.1).2.2 (by norm_num;exact (lt_of_not_ge hl).le)
      have hhigh : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q≤7-iOriginalStubPhysicalHeight := by
        rw [←iIntegerFaceHeight_stub_separators_99.2]
        exact (iMixedParameterHeight_compare_vertical_face (δ:=99/100) (by norm_num) (by norm_num)
          q 48 source_i_stub_separator_faces_vertical.2).1.2 (by norm_num;exact (lt_of_not_ge hu).le)
      rw [collarTaperWeight_middle (lt_of_not_ge hl).le (lt_of_not_ge hu).le,
        iPhysicalTaperWeight_middle hlow hhigh]

 theorem iTaperedSourceWidth_eq_physicalWidth (η : ℝ) (q : parameterCylinder) :
    iTaperedSourceWidth η ((q : UnitSpace) 2)=
      iTaperedPhysicalWidth η (iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q) := by
  unfold iTaperedSourceWidth iTaperedPhysicalWidth
  rw [collarTaperWeight_eq_iPhysicalTaperWeight]

 theorem iTaperedSourceWidth_reflection (η t : ℝ) :
    iTaperedSourceWidth η (49-t)=iTaperedSourceWidth η t := by
  unfold iTaperedSourceWidth collarTaperWeight
  rw [show (49 : ℝ)-(49-t)=t by ring,min_comm (49-t) t]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.collarTaperWeight_first
#print axioms RicciVerification.Grushin.Wu.collarTaperWeight_last
#print axioms RicciVerification.Grushin.Wu.collarTaperWeight_middle
#print axioms RicciVerification.Grushin.Wu.collarTaperWeight_eq_iPhysicalTaperWeight
#print axioms RicciVerification.Grushin.Wu.iTaperedSourceWidth_eq_physicalWidth
#print axioms RicciVerification.Grushin.Wu.iTaperedSourceWidth_reflection
