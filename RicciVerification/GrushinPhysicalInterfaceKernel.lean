module

public import RicciVerification.GrushinPhysicalInterfaceSection
public import RicciVerification.GrushinHorizontalAxisIdentification

/-! Genuine WHOLE-original-tube kernel/outer radii near each actual
horizontal-tangent interface. The model center is proved to be the SAME
global zero-label horizontal axis point. Translation then gives an actual
kernel ball about0 for the centered section. Full interfaces and both
preimages are supplied by the preceding physical slice equality. Other
height cases, framing and shell are separate. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def horizontalSectionCenteringAffine (z : HorizontalLevel) : CrossSpace→ᵃ[ℝ]CrossSpace :=
    (AffineMap.id ℝ CrossSpace)-AffineMap.const ℝ CrossSpace (originalHorizontalPoint zeroLabelParameter z)

 theorem horizontalSectionCenteringAffine_apply (z : HorizontalLevel) (x : CrossSpace) :
    horizontalSectionCenteringAffine z x=x-originalHorizontalPoint zeroLabelParameter z := rfl

 theorem centeredOriginalHorizontalSection_eq_centering_image (r : ℝ) (z : HorizontalLevel) :
    centeredOriginalHorizontalSection r z=horizontalSectionCenteringAffine z '' uncenteredOriginalHorizontalSection r z := by
  change (fun q : parameterCylinder => originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z) '' horizontalLabelDomain r=
    horizontalSectionCenteringAffine z '' ((fun q : parameterCylinder => originalHorizontalPoint q z) '' horizontalLabelDomain r)
  rw [image_image]
  rfl

 theorem iPhysicalInterface_axis_point (z : HorizontalLevel) (j : Fin 48)
    (hj : gridCoord (iInterfaceTangent j) 2=0) (hk : |iChildSectionLevel (99/100) j.succ z|≤7/2) :
    originalHorizontalPoint zeroLabelParameter z=
      iInterfacePlaneAffine j (referenceBendPlane (iChildSectionLevel (99/100) j.succ z,0)) := by
  let level : ℝ := iChildSectionLevel (99/100) j.succ z
  let H := iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
  change |level|≤7/2 at hk
  have hfor (previous : Bool) (ht : if previous then level∈Icc (-7/2 : ℝ) 0 else level∈Icc (0 : ℝ) (7/2)) :
      originalHorizontalPoint zeroLabelParameter z=iInterfacePlaneAffine j (referenceBendPlane (level,0)) := by
    have hm := iInterfaceSourcePoint_mem_strip j hj previous (y:=0) (b:=0) (r:=0) (t:=level) (by norm_num) (by norm_num) (by norm_num) ht
    let q : parameterCylinder := ⟨iInterfaceSourcePoint j 0 0 level,parameterStrip_subset_cylinder (iInterfaceSide j previous) hm⟩
    have h0 : (q : UnitSpace) 0=0 := by change iInterfaceLabels j 0 0 0=0;simp [iInterfaceLabels]
    have h1 : (q : UnitSpace) 1=0 := by change iInterfaceLabels j 0 0 1=0;simp [iInterfaceLabels]
    have hglu : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=
        iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j 0 0 level) :=
      iClosedStripSystem_glued_apply (iInterfaceSide j previous) q hm
    have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) := by
      change H (iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2=(z : ℝ)
      rw [hglu]
      apply (iInterface_deformed_level_iff_99 j hj previous (y:=0) (b:=0) (r:=0) (t:=level) (by norm_num) (by norm_num) (by norm_num) ht z).2
      change level+(7/99)*(0 : ℝ)=iChildSectionLevel (99/100) j.succ z
      dsimp [level]
      ring
    have hhalf : if previous then -7/2≤level else level≤7/2 := by
      cases previous
      · exact ht.2
      · exact ht.1
    have hMap := iInterface_half_map j hj previous 0 0 level hhalf
    have hF : interfaceFactor (iInterfaceFactorCode j previous 0 : ℝ) (iInterfaceFactorCode j previous 1 : ℝ) 0 0=1 := by
      unfold interfaceFactor
      ring
    rw [hF,mul_one] at hMap
    calc
      _ = crossCoordinates (H (iClosedStripSystem.gluedHomeomorph q : UnitSpace)) :=
        originalHorizontalPoint_zero_of_parameter q z h0 h1 hg
      _ = crossCoordinates (H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j 0 0 level))) := by rw [hglu]
      _ = crossCoordinates (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j 0 0 level)) :=
        iOriginalHeightHomeomorph_cross (δ:=99/100) (by norm_num) (by norm_num) _
      _ = _ := (congrArg crossCoordinates hMap).trans (iInterfaceRawPoint_cross j level 0 0)
  rcases le_total level 0 with ht | ht
  · exact hfor true ⟨by linarith only [(abs_le.mp hk).1],ht⟩
  · exact hfor false ⟨ht,(abs_le.mp hk).2⟩

 theorem uncenteredOriginalHorizontalSection_interface_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (hk : |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r) {c : CrossSpace}
    (hd : dist c (originalHorizontalPoint zeroLabelParameter z)≤r/9900) :
    c∈uncenteredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ c (uncenteredOriginalHorizontalSection (r/7) z) := by
  have hA := iPhysicalInterface_axis_point z j hj (hk.trans (by nlinarith only [hr]))
  rw [hA] at hd
  rw [uncenteredOriginalHorizontalSection_physical_interface hr0 hr z j hj hk]
  apply iInterfacePlaneAffine_kernel_ball j hj
    (p:=referenceBendPlane (iChildSectionLevel (99/100) j.succ z,0)) (ρ:=(7/99)*r/100)
  · intro x hx
    simpa only [iPhysicalInterfaceModel] using referenceInterfaceSection_euclidean_kernel_ball hr0 hr
      (by norm_num) (by norm_num) (iInterfaceFactorCode_real_bound j hj true 0)
      (iInterfaceFactorCode_real_bound j hj true 1) (iInterfaceFactorCode_real_bound j hj false 0)
      (iInterfaceFactorCode_real_bound j hj false 1) hk hx
  · simpa only [show ((7/99 : ℝ)*r/100)/7=r/9900 by ring] using hd

 theorem uncenteredOriginalHorizontalSection_interface_outer {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (hk : |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r) {c : CrossSpace}
    (hc : c∈uncenteredOriginalHorizontalSection (r/7) z) :
    dist c (originalHorizontalPoint zeroLabelParameter z)≤3*r/7 := by
  have hA := iPhysicalInterface_axis_point z j hj (hk.trans (by nlinarith only [hr]))
  rw [hA]
  rw [uncenteredOriginalHorizontalSection_physical_interface hr0 hr z j hj hk] at hc
  apply iInterfacePlaneAffine_outer_radius j hj (R:=3*r) (hc:=hc)
  rintro p ⟨q,hq,rfl⟩
  exact referenceInterfaceSection_euclidean_outer_radius hr0 hr (by norm_num) (by norm_num)
    (iInterfaceFactorCode_real_bound j hj true 0) (iInterfaceFactorCode_real_bound j hj true 1)
    (iInterfaceFactorCode_real_bound j hj false 0) (iInterfaceFactorCode_real_bound j hj false 1) hk hq

 theorem centeredOriginalHorizontalSection_interface_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (hk : |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r) {v : CrossSpace}
    (hd : dist v 0≤r/9900) :
    v∈centeredOriginalHorizontalSection (r/7) z ∧ StarConvex ℝ v (centeredOriginalHorizontalSection (r/7) z) := by
  have hd' : dist (v+originalHorizontalPoint zeroLabelParameter z) (originalHorizontalPoint zeroLabelParameter z)≤r/9900 := by
    simpa only [dist_eq_norm,add_sub_cancel_right,sub_zero] using hd
  have h := uncenteredOriginalHorizontalSection_interface_kernel hr0 hr z j hj hk hd'
  have he : horizontalSectionCenteringAffine z (v+originalHorizontalPoint zeroLabelParameter z)=v := by
    change (v+originalHorizontalPoint zeroLabelParameter z)-originalHorizontalPoint zeroLabelParameter z=v
    abel
  have hs := StarConvex.affine_image (horizontalSectionCenteringAffine z) h.2
  rw [he] at hs
  rw [centeredOriginalHorizontalSection_eq_centering_image]
  exact ⟨⟨v+originalHorizontalPoint zeroLabelParameter z,h.1,he⟩,hs⟩

 theorem centeredOriginalHorizontalSection_interface_outer {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (hk : |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r) {v : CrossSpace}
    (hv : v∈centeredOriginalHorizontalSection (r/7) z) : dist v 0≤3*r/7 := by
  rw [centeredOriginalHorizontalSection_eq_centering_image] at hv
  obtain ⟨c,hc,rfl⟩ := hv
  simpa only [horizontalSectionCenteringAffine_apply,dist_eq_norm,sub_zero] using
    uncenteredOriginalHorizontalSection_interface_outer hr0 hr z j hj hk hc

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.horizontalSectionCenteringAffine_apply
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_eq_centering_image
#print axioms RicciVerification.Grushin.Wu.iPhysicalInterface_axis_point
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_interface_kernel
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_interface_outer
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_interface_kernel
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_interface_outer
