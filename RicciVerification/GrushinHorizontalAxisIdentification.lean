module

public import RicciVerification.GrushinHorizontalSectionSlices

/-! Actual horizontal-chart point identification from an ORIGINAL labelled
parameter with the same transverse data and the desired physical height.
The true mixed fibre homeomorphism is inverted explicitly. In particular,
a zero-label source point identifies the ACTUAL section axis, allowing
later child/interface centers to be compared with the same global center.
No source preimage or physical height is inferred without its hypotheses. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem originalHorizontalPoint_of_parameter (p q : parameterCylinder) (z : HorizontalLevel)
    (h0 : (q : UnitSpace) 0=(p : UnitSpace) 0) (h1 : (q : UnitSpace) 1=(p : UnitSpace) 1)
    (hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ)) :
    originalHorizontalPoint p z=crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num)
      (by norm_num) (iClosedStripSystem.gluedHomeomorph q)) := by
  let K := iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num)
  have hK : K q=horizontalSourceAt p z := by
    change iMixedFibreChartMap (δ:=99/100) (by norm_num) (by norm_num) q=horizontalSourceAt p z
    apply Subtype.ext
    ext d
    fin_cases d
    · exact h0
    · exact h1
    · change 7*iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=7*(z : ℝ)
      rw [hg]
  have hi : K.symm (horizontalSourceAt p z)=q := by rw [←hK,Homeomorph.symm_apply_apply]
  change crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
    (iClosedStripSystem.gluedHomeomorph (K.symm (horizontalSourceAt p z))))=_
  rw [hi]

 theorem originalHorizontalPoint_zero_of_parameter (q : parameterCylinder) (z : HorizontalLevel)
    (h0 : (q : UnitSpace) 0=0) (h1 : (q : UnitSpace) 1=0)
    (hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ)) :
    originalHorizontalPoint zeroLabelParameter z=crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100)
      (by norm_num) (by norm_num) (iClosedStripSystem.gluedHomeomorph q)) := by
  exact originalHorizontalPoint_of_parameter zeroLabelParameter q z h0 h1 hg

 theorem originalHorizontalPoint_zero_lift_parameter (q : parameterCylinder) (z : HorizontalLevel)
    (h0 : (q : UnitSpace) 0=0) (h1 : (q : UnitSpace) 1=0)
    (hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ)) :
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iClosedStripSystem.gluedHomeomorph q)=
      joinCrossHeight (originalHorizontalPoint zeroLabelParameter z) z := by
  have hc := originalHorizontalPoint_zero_of_parameter q z h0 h1 hg
  change iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
    (iClosedStripSystem.gluedHomeomorph q) 2=(z : ℝ) at hg
  calc
    _ = joinCrossHeight (crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iClosedStripSystem.gluedHomeomorph q)))
      (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) (iClosedStripSystem.gluedHomeomorph q) 2) :=
      (joinCrossHeight_crossCoordinates _).symm
    _ = _ := by rw [←hc,hg]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_of_parameter
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_of_parameter
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_zero_lift_parameter
