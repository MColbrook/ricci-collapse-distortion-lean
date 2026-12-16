module

public import RicciVerification.GrushinInterfaceHalfCoordinates
public import RicciVerification.GrushinIntegerFaceHeight

/-! The ACTUAL ambient height deformation on both neighboring endpoint
halves has one common reference equation. Whole source membership is paid
before using the on-tube height formula. The common level is expressed
relative to the actual shared integer-face height. Source-axis heights and
all factors7/49 are retained. No full paired-image or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iInterfaceFaceIndex (j : Fin 48) : Fin 50 := ⟨j.succ.val,by omega⟩

 theorem iIntegerFace_interface_indices (j : Fin 48) :
    iIntegerFaceChild (iInterfaceFaceIndex j)=j.succ ∧ iIntegerFaceNode (iInterfaceFaceIndex j)=0 := by
  constructor
  · apply Fin.ext
    dsimp [iIntegerFaceChild,iInterfaceFaceIndex]
    omega
  · have hn : (iInterfaceFaceIndex j).val≠49 := by dsimp [iInterfaceFaceIndex];omega
    simp only [iIntegerFaceNode,hn,ite_false]

 theorem iIntegerFaceHeight_interface_formula {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (j : Fin 48) :
    iIntegerFaceHeight hδ0 hδ1 (iInterfaceFaceIndex j)=
      (1-δ)*corePoint (iInterfacePoint j) 2+δ*(j.succ.val : ℝ)/7 := by
  unfold iIntegerFaceHeight
  rw [iMixedParameterHeight_formula]
  have hz : (iClosedStripSystem.gluedHomeomorph (integerZeroParameter (iInterfaceFaceIndex j)) : UnitSpace) 2=
      corePoint (iInterfacePoint j) 2 := by
    rw [iOriginalCore_integer_face (integerZeroParameter (iInterfaceFaceIndex j)) (iInterfaceFaceIndex j) rfl,
      iIntegerFaceMap_coordinate]
    simp only [zero_mul,add_zero]
    rw [iIntegerFacePoint,(iIntegerFace_interface_indices j).1,(iIntegerFace_interface_indices j).2]
    change corePoint (iInterfacePoint j) 2+(0 : ℝ)*(gridCoord (iIntegerFaceNormal (iInterfaceFaceIndex j) 0) 2 : ℝ)+
      (0 : ℝ)*(gridCoord (iIntegerFaceNormal (iInterfaceFaceIndex j) 1) 2 : ℝ)=corePoint (iInterfacePoint j) 2
    ring
  rw [hz]
  rfl

 theorem iInterface_deformed_height {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (previous : Bool)
    {y b r t : ℝ} (hr : r≤3) (hy : |y|≤r) (hb : |b|≤r)
    (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) :
    iOriginalHeightHomeomorph hδ0 hδ1 (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)) 2=
      (1-δ)*(corePoint (iInterfacePoint j) 2+b/7)+δ*((j.succ.val : ℝ)+t/7)/7 := by
  have hm := iInterfaceSourcePoint_mem_strip j hj previous hr hy hb ht
  have h := iOriginalHeightHomeomorph_strip_height hδ0 hδ1 (iInterfaceSide j previous) hm
  have hh : if previous then -7/2≤t else t≤7/2 := by
    cases previous
    · exact ht.2
    · exact ht.1
  have hz : iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t) 2=
      corePoint (iInterfacePoint j) 2+b/7 :=
    (congrArg (fun q : UnitSpace => q 2) (iInterface_half_map j hj previous y b t hh)).trans
      (iInterfaceRawPoint_height j hj _ y b)
  rw [hz] at h
  exact h

 theorem iInterface_deformed_level_iff {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (previous : Bool)
    {y b r t : ℝ} (hr : r≤3) (hy : |y|≤r) (hb : |b|≤r)
    (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) (z : ℝ) :
    iOriginalHeightHomeomorph hδ0.le hδ1 (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)) 2=z ↔
      t+(7*(1-δ)/δ)*b=iChildSectionLevel δ j.succ z := by
  rw [iInterface_deformed_height hδ0.le hδ1 j hj previous hr hy hb ht]
  exact iChildSectionLevel_iff hδ0.ne' j.succ b t z

 theorem iInterface_level_face_offset {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (j : Fin 48) (z : ℝ) :
    iChildSectionLevel δ j.succ z=
      49*(z-iIntegerFaceHeight hδ0.le hδ1 (iInterfaceFaceIndex j))/δ := by
  rw [iIntegerFaceHeight_interface_formula]
  unfold iChildSectionLevel iInterfacePoint
  field_simp [hδ0.ne'] <;> ring

 theorem iInterface_deformed_level_iff_99
    (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (previous : Bool)
    {y b r t : ℝ} (hr : r≤3) (hy : |y|≤r) (hb : |b|≤r)
    (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) (z : ℝ) :
    iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)) 2=z ↔
        t+(7/99)*b=iChildSectionLevel (99/100) j.succ z := by
  have h := iInterface_deformed_level_iff (δ:=99/100) (by norm_num) (by norm_num) j hj previous hr hy hb ht z
  rw [iOriginalMix_reference_coefficient.1] at h
  exact h

 theorem iInterfaceSourcePoint_zero_labels (j : Fin 48) (t : ℝ) :
    iInterfaceSourcePoint j 0 0 t=stripPoint 0 0 ((j.succ.val : ℝ)+t/7) := by
  ext d
  fin_cases d <;> simp [iInterfaceSourcePoint,iInterfaceLabels,stripPoint]

 theorem iInterface_axis_height {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (previous : Bool) {t : ℝ}
    (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) :
    iOriginalHeightHomeomorph hδ0 hδ1 (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j 0 0 t)) 2=
      iIntegerFaceHeight hδ0 hδ1 (iInterfaceFaceIndex j)+δ*t/49 := by
  rw [iInterface_deformed_height hδ0 hδ1 j hj previous (r:=0) (by norm_num) (by norm_num) (by norm_num) ht,
    iIntegerFaceHeight_interface_formula]
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iIntegerFace_interface_indices
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_interface_formula
#print axioms RicciVerification.Grushin.Wu.iInterface_deformed_height
#print axioms RicciVerification.Grushin.Wu.iInterface_deformed_level_iff
#print axioms RicciVerification.Grushin.Wu.iInterface_level_face_offset
#print axioms RicciVerification.Grushin.Wu.iInterface_deformed_level_iff_99
#print axioms RicciVerification.Grushin.Wu.iInterfaceSourcePoint_zero_labels
#print axioms RicciVerification.Grushin.Wu.iInterface_axis_height
