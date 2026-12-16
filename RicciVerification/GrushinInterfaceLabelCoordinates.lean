module

public import RicciVerification.GrushinInterfaceFrameCertificates
public import RicciVerification.GrushinInterfaceScalar

/-! Real square-coordinate inverses for ACTUAL horizontal-tangent faces.
Finite signed-frame certificates are lifted to exact real identities,
label bounds, branch factors and the entire actual shared-face map.
The physical coordinates y,b are normalized by7; the source labels are
therefore bounded byr/7. No physical paired-slice equality is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iInterfaceLabels (j : Fin 48) (y b : ℝ) (k : Fin 2) : ℝ :=
    ((iInterfaceNormalProjection j k 0 : ℝ)*y+(iInterfaceNormalProjection j k 1 : ℝ)*b)/7
 def iInterfacePhysicalCoordinates (j : Fin 48) (a b : ℝ) (h : Fin 2) : ℝ :=
    7*(a*(iInterfaceNormalProjection j 0 h : ℝ)+b*(iInterfaceNormalProjection j 1 h : ℝ))
 def iInterfaceFaceMap (j : Fin 48) (y b : ℝ) : UnitSpace :=
    iStripMap j.succ (stripPoint (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) (j.succ.val : ℝ))

 theorem iInterface_row_gram_real (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (k l : Fin 2) :
    (iInterfaceNormalProjection j k 0 : ℝ)*(iInterfaceNormalProjection j l 0 : ℝ)+
      (iInterfaceNormalProjection j k 1 : ℝ)*(iInterfaceNormalProjection j l 1 : ℝ)=if k=l then 1 else 0 := by
  have h := (source_i_interface_frame_codes j hj).2.1 k l
  simp only [Fin.sum_univ_two] at h
  exact_mod_cast h

 theorem iInterface_col_gram_real (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (h l : Fin 2) :
    (iInterfaceNormalProjection j 0 h : ℝ)*(iInterfaceNormalProjection j 0 l : ℝ)+
      (iInterfaceNormalProjection j 1 h : ℝ)*(iInterfaceNormalProjection j 1 l : ℝ)=if h=l then 1 else 0 := by
  have hc := (source_i_interface_frame_codes j hj).2.2.1 h l
  simp only [Fin.sum_univ_two] at hc
  exact_mod_cast hc

 theorem iInterface_row_abs_real (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (k : Fin 2) :
    |(iInterfaceNormalProjection j k 0 : ℝ)|+|(iInterfaceNormalProjection j k 1 : ℝ)|=1 := by
  exact_mod_cast (source_i_interface_frame_codes j hj).2.2.2.1 k

 theorem iInterface_col_abs_real (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (h : Fin 2) :
    |(iInterfaceNormalProjection j 0 h : ℝ)|+|(iInterfaceNormalProjection j 1 h : ℝ)|=1 := by
  exact_mod_cast (source_i_interface_frame_codes j hj).2.2.2.2 h

 theorem iInterfaceLabels_right_inverse (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (y b : ℝ) (h : Fin 2) :
    iInterfacePhysicalCoordinates j (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) h=if h=0 then y else b := by
  calc
    _ = y*((iInterfaceNormalProjection j 0 0 : ℝ)*(iInterfaceNormalProjection j 0 h : ℝ)+
          (iInterfaceNormalProjection j 1 0 : ℝ)*(iInterfaceNormalProjection j 1 h : ℝ))+
        b*((iInterfaceNormalProjection j 0 1 : ℝ)*(iInterfaceNormalProjection j 0 h : ℝ)+
          (iInterfaceNormalProjection j 1 1 : ℝ)*(iInterfaceNormalProjection j 1 h : ℝ)) := by
      unfold iInterfacePhysicalCoordinates iInterfaceLabels
      ring
    _ = _ := by
      rw [iInterface_col_gram_real j hj 0 h,iInterface_col_gram_real j hj 1 h]
      fin_cases h <;> norm_num

 theorem iInterfaceLabels_left_inverse (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (a b : ℝ) (k : Fin 2) :
    iInterfaceLabels j (iInterfacePhysicalCoordinates j a b 0) (iInterfacePhysicalCoordinates j a b 1) k=
      if k=0 then a else b := by
  calc
    _ = a*((iInterfaceNormalProjection j k 0 : ℝ)*(iInterfaceNormalProjection j 0 0 : ℝ)+
          (iInterfaceNormalProjection j k 1 : ℝ)*(iInterfaceNormalProjection j 0 1 : ℝ))+
        b*((iInterfaceNormalProjection j k 0 : ℝ)*(iInterfaceNormalProjection j 1 0 : ℝ)+
          (iInterfaceNormalProjection j k 1 : ℝ)*(iInterfaceNormalProjection j 1 1 : ℝ)) := by
      unfold iInterfaceLabels iInterfacePhysicalCoordinates
      ring
    _ = _ := by
      rw [iInterface_row_gram_real j hj k 0,iInterface_row_gram_real j hj k 1]
      fin_cases k <;> norm_num

 theorem iInterfaceLabels_bounded (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    {y b r : ℝ} (hy : |y|≤r) (hb : |b|≤r) (k : Fin 2) : |iInterfaceLabels j y b k|≤r/7 := by
  have hsum : |(iInterfaceNormalProjection j k 0 : ℝ)*y+(iInterfaceNormalProjection j k 1 : ℝ)*b|≤r := by
    calc
      _ ≤ |(iInterfaceNormalProjection j k 0 : ℝ)*y|+|(iInterfaceNormalProjection j k 1 : ℝ)*b| := abs_add_le _ _
      _ ≤ |(iInterfaceNormalProjection j k 0 : ℝ)| * r+|(iInterfaceNormalProjection j k 1 : ℝ)| * r := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      _ = (|(iInterfaceNormalProjection j k 0 : ℝ)|+|(iInterfaceNormalProjection j k 1 : ℝ)|)*r := by ring
      _ = _ := by rw [iInterface_row_abs_real j hj k,one_mul]
  rw [iInterfaceLabels,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<7)]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

 theorem iInterfacePhysicalCoordinates_bounded (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    {a b r : ℝ} (ha : |a|≤r/7) (hb : |b|≤r/7) (h : Fin 2) : |iInterfacePhysicalCoordinates j a b h|≤r := by
  have hsum : |a*(iInterfaceNormalProjection j 0 h : ℝ)+b*(iInterfaceNormalProjection j 1 h : ℝ)|≤r/7 := by
    calc
      _ ≤ |a*(iInterfaceNormalProjection j 0 h : ℝ)|+|b*(iInterfaceNormalProjection j 1 h : ℝ)| := abs_add_le _ _
      _ ≤ (r/7)*|(iInterfaceNormalProjection j 0 h : ℝ)|+(r/7)*|(iInterfaceNormalProjection j 1 h : ℝ)| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ = (r/7)*(|(iInterfaceNormalProjection j 0 h : ℝ)|+|(iInterfaceNormalProjection j 1 h : ℝ)|) := by ring
      _ = _ := by rw [iInterface_col_abs_real j hj h,mul_one]
  rw [iInterfacePhysicalCoordinates,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7)]
  nlinarith only [hsum]

 theorem iInterfaceFactorCode_real_bound (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (previous : Bool) (h : Fin 2) : |(iInterfaceFactorCode j previous h : ℝ)|≤1 := by
  exact_mod_cast source_i_interface_factor_codes j previous h hj

 theorem iInterfaceLabels_factor (j : Fin 48) (previous : Bool) (y b : ℝ) :
    (if UnitStraight iCoreVertices (iInterfaceSide j previous) then 1 else
      1-2*quarterY (iChildTwist (iInterfaceSide j previous)) (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1))=
      interfaceFactor (iInterfaceFactorCode j previous 0 : ℝ) (iInterfaceFactorCode j previous 1 : ℝ) y b := by
  by_cases hs : UnitStraight iCoreVertices (iInterfaceSide j previous)
  · simp only [iInterfaceFactorCode,ite_eq_left hs,Int.cast_zero,interfaceFactor]
    ring
  · simp only [iInterfaceFactorCode,ite_eq_right hs,Fin.sum_univ_two,Int.cast_neg,Int.cast_add,Int.cast_mul]
    rw [quarterY_code_formula]
    unfold iInterfaceLabels interfaceFactor
    ring

 theorem iInterfaceFaceMap_formula (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (y b : ℝ) :
    iInterfaceFaceMap j y b=corePoint (iInterfacePoint j)+(y/7) • gridDirectionVector (iInterfaceOtherHorizontal j)+
      (b/7) • coordinateUnitVector 2 := by
  have h0 := iInterfaceLabels_right_inverse j hj y b 0
  have h1 := iInterfaceLabels_right_inverse j hj y b 1
  change 7*(iInterfaceLabels j y b 0*(iInterfaceNormalProjection j 0 0 : ℝ)+
    iInterfaceLabels j y b 1*(iInterfaceNormalProjection j 1 0 : ℝ))=y at h0
  change 7*(iInterfaceLabels j y b 0*(iInterfaceNormalProjection j 0 1 : ℝ)+
    iInterfaceLabels j y b 1*(iInterfaceNormalProjection j 1 1 : ℝ))=b at h1
  have h0' : iInterfaceLabels j y b 0*(iInterfaceNormalProjection j 0 0 : ℝ)+
      iInterfaceLabels j y b 1*(iInterfaceNormalProjection j 1 0 : ℝ)=y/7 := by linarith only [h0]
  have h1' : iInterfaceLabels j y b 0*(iInterfaceNormalProjection j 0 1 : ℝ)+
      iInterfaceLabels j y b 1*(iInterfaceNormalProjection j 1 1 : ℝ)=b/7 := by linarith only [h1]
  ext d
  have hn (k : Fin 2) : (gridCoord (iInterfaceNormal j k) d : ℝ)=
      (iInterfaceNormalProjection j k 0 : ℝ)*(gridCoord (iInterfaceOtherHorizontal j) d : ℝ)+
      (iInterfaceNormalProjection j k 1 : ℝ)*(if d=2 then 1 else 0) := by
    exact_mod_cast (source_i_interface_frame_codes j hj).1 k d
  change iStripMap j.succ (stripPoint (iInterfaceLabels j y b 0) (iInterfaceLabels j y b 1) (j.succ.val : ℝ)) d=_
  rw [iStripMap_entry_coordinate,←iNodeNormal_entry,←iNodeNormal_entry]
  change corePoint (iInterfacePoint j) d+iInterfaceLabels j y b 0*(gridCoord (iInterfaceNormal j 0) d : ℝ)+
    iInterfaceLabels j y b 1*(gridCoord (iInterfaceNormal j 1) d : ℝ)=_
  calc
    _ = corePoint (iInterfacePoint j) d+
        (iInterfaceLabels j y b 0*(iInterfaceNormalProjection j 0 0 : ℝ)+
          iInterfaceLabels j y b 1*(iInterfaceNormalProjection j 1 0 : ℝ))*(gridCoord (iInterfaceOtherHorizontal j) d : ℝ)+
        (iInterfaceLabels j y b 0*(iInterfaceNormalProjection j 0 1 : ℝ)+
          iInterfaceLabels j y b 1*(iInterfaceNormalProjection j 1 1 : ℝ))*(if d=2 then 1 else 0) := by rw [hn 0,hn 1];ring
    _ = _ := by
      rw [h0',h1']
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,gridDirectionVector,coordinateUnitVector]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iInterface_row_gram_real
#print axioms RicciVerification.Grushin.Wu.iInterface_col_gram_real
#print axioms RicciVerification.Grushin.Wu.iInterface_row_abs_real
#print axioms RicciVerification.Grushin.Wu.iInterface_col_abs_real
#print axioms RicciVerification.Grushin.Wu.iInterfaceLabels_right_inverse
#print axioms RicciVerification.Grushin.Wu.iInterfaceLabels_left_inverse
#print axioms RicciVerification.Grushin.Wu.iInterfaceLabels_bounded
#print axioms RicciVerification.Grushin.Wu.iInterfacePhysicalCoordinates_bounded
#print axioms RicciVerification.Grushin.Wu.iInterfaceFactorCode_real_bound
#print axioms RicciVerification.Grushin.Wu.iInterfaceLabels_factor
#print axioms RicciVerification.Grushin.Wu.iInterfaceFaceMap_formula
