module

public import RicciVerification.GrushinOriginalStraightStubs
public import RicciVerification.GrushinVerticalFaceSlices
public import RicciVerification.GrushinStraightChildSections

/-! Actual full-width end-stub horizontal slices are literal squares.
Both separator faces have label-independent heights53/350 and7-53/350.
The true inverse chart and strict fixed-label order locate EVERY label
preimage in the proper stub. Its actual original coordinate formula then
identifies the horizontal point, before set equality and kernels are used. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 def iOriginalStubPhysicalHeight : ℝ := 53/350

 theorem source_i_stub_separator_faces_vertical :
    gridCoord (iIntegerFaceTangent (1 : Fin 50)) 2=1 ∧
      gridCoord (iIntegerFaceTangent (48 : Fin 50)) 2=1 := by decide

 theorem iIntegerFaceHeight_stub_separators_99 :
    iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (1 : Fin 50)=iOriginalStubPhysicalHeight ∧
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (48 : Fin 50)=7-iOriginalStubPhysicalHeight := by
  constructor
  · have h := iMixedParameterHeight_first_stub (δ:=99/100) (by norm_num) (by norm_num)
      (integerZeroParameter 1) (by norm_num [integerZeroParameter,stripPoint])
    change iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (integerZeroParameter 1)=iOriginalStubPhysicalHeight
    exact h.trans (by norm_num [integerZeroParameter,stripPoint,iOriginalStubPhysicalHeight])
  · have h := iMixedParameterHeight_last_stub (δ:=99/100) (by norm_num) (by norm_num)
      (integerZeroParameter 48) (by norm_num [integerZeroParameter,stripPoint])
    change iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (integerZeroParameter 48)=7-iOriginalStubPhysicalHeight
    exact h.trans (by norm_num [integerZeroParameter,stripPoint,iOriginalStubPhysicalHeight])

 theorem iMixedParameterHeight_first_stub_iff_99 (q : parameterCylinder) :
    iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q≤ iOriginalStubPhysicalHeight ↔
      (q : UnitSpace) 2≤1 := by
  have h := (iMixedParameterHeight_compare_vertical_face (δ:=99/100) (by norm_num) (by norm_num)
    q 1 source_i_stub_separator_faces_vertical.1).1
  rw [iIntegerFaceHeight_stub_separators_99.1] at h
  simpa only [Fin.val_one,Nat.cast_one] using h

 theorem iMixedParameterHeight_last_stub_iff_99 (q : parameterCylinder) :
    7-iOriginalStubPhysicalHeight≤ iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q ↔
      48≤(q : UnitSpace) 2 := by
  have h := (iMixedParameterHeight_compare_vertical_face (δ:=99/100) (by norm_num) (by norm_num)
    q 48 source_i_stub_separator_faces_vertical.2).2
  rw [iIntegerFaceHeight_stub_separators_99.2] at h
  norm_num only [Fin.val_natCast,Nat.cast_ofNat] at h
  exact h

 theorem originalHorizontalPoint_first_stub (p : parameterCylinder) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight) :
    originalHorizontalPoint p z=crossCoordinates (p : UnitSpace) := by
  let q := (iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num)).symm (horizontalSourceAt p z)
  have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) := by
    have h := iMixedFibreChart_inverse_height (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt p z)
    change iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(7*(z : ℝ))/7 at h
    exact h.trans (by ring)
  have ht : (q : UnitSpace) 2≤1 := (iMixedParameterHeight_first_stub_iff_99 q).1 (by rw [hg];exact hz)
  have hc : crossCoordinates (q : UnitSpace)=crossCoordinates (p : UnitSpace) :=
    (iMixedFibreChart_inverse_cross (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt p z)).trans rfl
  change crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
    (iClosedStripSystem.gluedHomeomorph q))=_
  rw [iOriginalHeightHomeomorph_cross,iOriginalCore_first_stub q ht]
  exact hc

 theorem originalHorizontalPoint_last_stub (p : parameterCylinder) (z : HorizontalLevel)
    (hz : 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    originalHorizontalPoint p z=crossCoordinates (p : UnitSpace) := by
  let q := (iMixedFibreChart (δ:=99/100) (by norm_num) (by norm_num)).symm (horizontalSourceAt p z)
  have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) := by
    have h := iMixedFibreChart_inverse_height (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt p z)
    change iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(7*(z : ℝ))/7 at h
    exact h.trans (by ring)
  have ht : 48≤(q : UnitSpace) 2 := (iMixedParameterHeight_last_stub_iff_99 q).1 (by rw [hg];exact hz)
  have hc : crossCoordinates (q : UnitSpace)=crossCoordinates (p : UnitSpace) :=
    (iMixedFibreChart_inverse_cross (δ:=99/100) (by norm_num) (by norm_num) (horizontalSourceAt p z)).trans rfl
  change crossCoordinates (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
    (iClosedStripSystem.gluedHomeomorph q))=_
  rw [iOriginalHeightHomeomorph_cross,iOriginalCore_last_stub q ht]
  exact hc

 theorem uncenteredOriginalHorizontalSection_stub_square {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    uncenteredOriginalHorizontalSection r z=referenceSectionRectangle r r 0 := by
  have hpoint (q : parameterCylinder) : originalHorizontalPoint q z=crossCoordinates (q : UnitSpace) := by
    rcases hz with h | h
    · exact originalHorizontalPoint_first_stub q z h
    · exact originalHorizontalPoint_last_stub q z h
  ext v
  constructor
  · rintro ⟨q,hq,he⟩
    change originalHorizontalPoint q z=v at he
    rw [hpoint] at he
    have h0 := congrArg (fun x : CrossSpace => x 0) he
    have h1 := congrArg (fun x : CrossSpace => x 1) he
    change (q : UnitSpace) 0=v 0 at h0
    change (q : UnitSpace) 1=v 1 at h1
    change |v 0|≤r ∧ |v 1-0|≤r
    change |(q : UnitSpace) 0|≤r ∧ |(q : UnitSpace) 1|≤r at hq
    simpa only [h0,h1,sub_zero] using hq
  · intro hv
    have ha : |v 0|≤r := hv.1
    have hb : |v 1|≤r := by simpa only [sub_zero] using hv.2
    let q : parameterCylinder := ⟨stripPoint (v 0) (v 1) 0,by
      refine ⟨?_,?_,by norm_num [stripPoint]⟩
      · change v 0∈Icc (-3/7 : ℝ) (3/7)
        exact ⟨by linarith only [(abs_le.mp ha).1,hr],(abs_le.mp ha).2.trans hr⟩
      · change v 1∈Icc (-3/7 : ℝ) (3/7)
        exact ⟨by linarith only [(abs_le.mp hb).1,hr],(abs_le.mp hb).2.trans hr⟩⟩
    refine ⟨q,⟨ha,hb⟩,?_⟩
    change originalHorizontalPoint q z=v
    rw [hpoint]
    ext d;fin_cases d <;> rfl

 theorem centeredOriginalHorizontalSection_stub_square {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    centeredOriginalHorizontalSection r z=referenceSectionRectangle r r 0 := by
  have ha : originalHorizontalPoint zeroLabelParameter z=0 := by
    rcases hz with h | h
    · rw [originalHorizontalPoint_first_stub zeroLabelParameter z h]
      ext d;fin_cases d <;> rfl
    · rw [originalHorizontalPoint_last_stub zeroLabelParameter z h]
      ext d;fin_cases d <;> rfl
  have he : centeredOriginalHorizontalSection r z=uncenteredOriginalHorizontalSection r z := by
    simp only [centeredOriginalHorizontalSection,uncenteredOriginalHorizontalSection,ha,sub_zero]
  rw [he]
  exact uncenteredOriginalHorizontalSection_stub_square hr z hz

 theorem centeredOriginalHorizontalSection_stub_kernel {r : ℝ} (hr : r≤3/7) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ))
    {v : CrossSpace} (hv : dist v 0≤r) :
    v∈centeredOriginalHorizontalSection r z ∧ StarConvex ℝ v (centeredOriginalHorizontalSection r z) := by
  rw [centeredOriginalHorizontalSection_stub_square hr z hz]
  apply referenceSectionRectangle_kernel (le_refl r) (le_refl r)
  have he : referenceBendPlane (0,0)=(0 : CrossSpace) := by ext d;fin_cases d <;> rfl
  simpa only [he] using hv

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_stub_separator_faces_vertical
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_stub_separators_99
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_first_stub_iff_99
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_last_stub_iff_99
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_first_stub
#print axioms RicciVerification.Grushin.Wu.originalHorizontalPoint_last_stub
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_stub_square
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_stub_square
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_stub_kernel
