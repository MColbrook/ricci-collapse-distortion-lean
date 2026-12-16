module

public import RicciVerification.GrushinInterfaceLabelCoordinates

/-! Exact real 3D endpoint-half formulas at ACTUAL shared horizontal-tangent
faces. Shared source labels and their inverse coordinate map are retained.
Both original child formulas use the same normalized face coordinates.
Admissible source-strip membership is proved separately from half-line
identities. No deformed paired-slice equality or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iInterfaceRawPoint (j : Fin 48) (x y b : ℝ) : UnitSpace :=
    corePoint (iInterfacePoint j)+(x/7) • gridDirectionVector (iInterfaceTangent j)+
      (y/7) • gridDirectionVector (iInterfaceOtherHorizontal j)+(b/7) • coordinateUnitVector 2
 def iInterfaceSourcePoint (j : Fin 48) (y b t : ℝ) : UnitSpace :=
    stripPoint (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) ((j.succ.val : ℝ)+t/7)

 theorem iInterfaceFaceMap_raw (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (y b : ℝ) :
    iInterfaceFaceMap j y b=iInterfaceRawPoint j 0 y b := by
  rw [iInterfaceFaceMap_formula j hj]
  simp only [iInterfaceRawPoint,zero_div,zero_smul,add_zero]

 theorem iInterfaceRawPoint_height (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (x y b : ℝ) :
    iInterfaceRawPoint j x y b 2=corePoint (iInterfacePoint j) 2+b/7 := by
  have hw := ((source_i_interface_tangent_axis_codes j).2 hj).1
  simp [iInterfaceRawPoint,PiLp.add_apply,PiLp.smul_apply,gridDirectionVector,coordinateUnitVector,hj,hw]

 theorem iInterface_next_half_map (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (y b t : ℝ) (ht : t≤7/2) :
    iStripMap j.succ (iInterfaceSourcePoint j y b t)=iInterfaceRawPoint j
      (t*interfaceFactor (iInterfaceFactorCode j false 0 : ℝ) (iInterfaceFactorCode j false 1 : ℝ) y b) y b := by
  have h := iStripMap_entry_half_displacement j.succ (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1)
    (t/7) (by linarith)
  change iStripMap j.succ (iInterfaceSourcePoint j y b t)=iInterfaceFaceMap j y b+
    ((t/7)*(if UnitStraight iCoreVertices (iInterfaceSide j false) then 1 else
      1-2*quarterY (iChildTwist (iInterfaceSide j false)) (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1))) •
      gridDirectionVector (iInterfaceTangent j) at h
  rw [iInterfaceLabels_factor j false y b,iInterfaceFaceMap_formula j hj] at h
  calc
    _ = corePoint (iInterfacePoint j)+(y/7) • gridDirectionVector (iInterfaceOtherHorizontal j)+
        (b/7) • coordinateUnitVector 2+
        ((t/7)*interfaceFactor (iInterfaceFactorCode j false 0 : ℝ) (iInterfaceFactorCode j false 1 : ℝ) y b) •
          gridDirectionVector (iInterfaceTangent j) := h
    _ = _ := by
      ext d
      simp only [iInterfaceRawPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring

 theorem iInterface_previous_half_map (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (y b t : ℝ) (ht : -7/2≤t) :
    iStripMap j.castSucc (iInterfaceSourcePoint j y b t)=iInterfaceRawPoint j
      (t*interfaceFactor (iInterfaceFactorCode j true 0 : ℝ) (iInterfaceFactorCode j true 1 : ℝ) y b) y b := by
  have h := iStripMap_exit_half_displacement j.castSucc (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1)
    (1+t/7) (by linarith)
  have hstep : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  have hstep' : (j.castSucc.val : ℝ)+1=(j.succ.val : ℝ) := hstep.symm
  have htime : (j.castSucc.val : ℝ)+(1+t/7)=(j.succ.val : ℝ)+t/7 := by
    rw [hstep]
    simp only [Fin.val_castSucc]
    ring
  have hface : iStripMap j.castSucc
      (stripPoint (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) (j.succ.val : ℝ))=iInterfaceFaceMap j y b := by
    change iStripMap j.castSucc (stripPoint (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) (j.succ.val : ℝ))=
      iStripMap j.succ (stripPoint (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) (j.succ.val : ℝ))
    simpa only [←hstep] using iStripMap_whole_seam j (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1)
  rw [htime,hstep',hface,source_i_interface_tangent_match j,show (1+t/7)-1=t/7 by ring] at h
  change iStripMap j.castSucc (iInterfaceSourcePoint j y b t)=iInterfaceFaceMap j y b+
    ((t/7)*(if UnitStraight iCoreVertices (iInterfaceSide j true) then 1 else
      1-2*quarterY (iChildTwist (iInterfaceSide j true)) (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1))) •
      gridDirectionVector (iInterfaceTangent j) at h
  rw [iInterfaceLabels_factor j true y b,iInterfaceFaceMap_formula j hj] at h
  calc
    _ = corePoint (iInterfacePoint j)+(y/7) • gridDirectionVector (iInterfaceOtherHorizontal j)+
        (b/7) • coordinateUnitVector 2+
        ((t/7)*interfaceFactor (iInterfaceFactorCode j true 0 : ℝ) (iInterfaceFactorCode j true 1 : ℝ) y b) •
          gridDirectionVector (iInterfaceTangent j) := h
    _ = _ := by
      ext d
      simp only [iInterfaceRawPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring

 theorem iInterface_half_map (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (previous : Bool) (y b t : ℝ) (ht : if previous then -7/2≤t else t≤7/2) :
    iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)=iInterfaceRawPoint j
      (t*interfaceFactor (iInterfaceFactorCode j previous 0 : ℝ) (iInterfaceFactorCode j previous 1 : ℝ) y b) y b := by
  cases previous
  · exact iInterface_next_half_map j hj y b t ht
  · exact iInterface_previous_half_map j hj y b t ht

 theorem iInterfaceSourcePoint_reconstruct (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (q : UnitSpace) :
    iInterfaceSourcePoint j (iInterfacePhysicalCoordinates j (q 0) (q 1) 0)
      (iInterfacePhysicalCoordinates j (q 0) (q 1) 1) (7*(q 2-(j.succ.val : ℝ)))=q := by
  ext d
  fin_cases d
  · change iInterfaceLabels j (iInterfacePhysicalCoordinates j (q 0) (q 1) 0)
      (iInterfacePhysicalCoordinates j (q 0) (q 1) 1) 0=q 0
    simpa using iInterfaceLabels_left_inverse j hj (q 0) (q 1) 0
  · change iInterfaceLabels j (iInterfacePhysicalCoordinates j (q 0) (q 1) 0)
      (iInterfacePhysicalCoordinates j (q 0) (q 1) 1) 1=q 1
    simpa using iInterfaceLabels_left_inverse j hj (q 0) (q 1) 1
  · change (j.succ.val : ℝ)+(7*(q 2-(j.succ.val : ℝ)))/7=q 2
    ring

 theorem iInterfaceSourcePoint_mem_strip (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (previous : Bool) {y b r t : ℝ} (hr : r≤3) (hy : |y|≤r) (hb : |b|≤r)
    (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) :
    iInterfaceSourcePoint j y b t∈parameterStrip (iInterfaceSide j previous) := by
  have h0 : |iInterfaceLabels j y b 0|≤3/7 := (iInterfaceLabels_bounded j hj hy hb 0).trans (by linarith only [hr])
  have h1 : |iInterfaceLabels j y b 1|≤3/7 := (iInterfaceLabels_bounded j hj hy hb 1).trans (by linarith only [hr])
  have h0' : iInterfaceLabels j y b 0∈Icc (-3/7 : ℝ) (3/7) :=
    ⟨by linarith [(abs_le.mp h0).1],(abs_le.mp h0).2⟩
  have h1' : iInterfaceLabels j y b 1∈Icc (-3/7 : ℝ) (3/7) :=
    ⟨by linarith [(abs_le.mp h1).1],(abs_le.mp h1).2⟩
  cases previous
  · change t∈Icc (0 : ℝ) (7/2) at ht
    change iInterfaceLabels j y b 0∈Icc (-3/7 : ℝ) (3/7) ∧
      iInterfaceLabels j y b 1∈Icc (-3/7 : ℝ) (3/7) ∧
      (j.succ.val : ℝ)+t/7∈Icc (j.succ.val : ℝ) ((j.succ.val : ℝ)+1)
    exact ⟨h0',h1',⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  · change t∈Icc (-7/2 : ℝ) 0 at ht
    have hs : (j.succ.val : ℝ)=(j.castSucc.val : ℝ)+1 := by norm_num [Fin.val_succ]
    change iInterfaceLabels j y b 0∈Icc (-3/7 : ℝ) (3/7) ∧
      iInterfaceLabels j y b 1∈Icc (-3/7 : ℝ) (3/7) ∧
      (j.succ.val : ℝ)+t/7∈Icc (j.castSucc.val : ℝ) ((j.castSucc.val : ℝ)+1)
    rw [hs]
    exact ⟨h0',h1',⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iInterfaceFaceMap_raw
#print axioms RicciVerification.Grushin.Wu.iInterfaceRawPoint_height
#print axioms RicciVerification.Grushin.Wu.iInterface_next_half_map
#print axioms RicciVerification.Grushin.Wu.iInterface_previous_half_map
#print axioms RicciVerification.Grushin.Wu.iInterface_half_map
#print axioms RicciVerification.Grushin.Wu.iInterfaceSourcePoint_reconstruct
#print axioms RicciVerification.Grushin.Wu.iInterfaceSourcePoint_mem_strip
