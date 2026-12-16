module

public import RicciVerification.GrushinVerticalFaceSlices
public import RicciVerification.GrushinPhysicalInterfaceKernel

/-! Exhaustive actual horizontal-height regimes for the original labelled
tube. Every height is in a horizontal-tangent interface band, on the proper
side of a vertical-tangent face band, or strictly between consecutive face
bands. The global inverse chart supplies an actual axis parameter; no
height coverage, endcap normalization or source-strip existence is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 theorem source_i_endpoint_faces_vertical :
    gridCoord (iIntegerFaceTangent (0 : Fin 50)) 2=1 ∧
      gridCoord (iIntegerFaceTangent (49 : Fin 50)) 2=1 := by decide

 theorem iIntegerFaceHeight_bottom {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    iIntegerFaceHeight hδ0 hδ1 (0 : Fin 50)=0 :=
    iMixedParameterHeight_zero hδ0 hδ1 (by norm_num [integerZeroParameter,stripPoint])

 theorem iIntegerFaceHeight_top {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    iIntegerFaceHeight hδ0 hδ1 (49 : Fin 50)=7 :=
    iMixedParameterHeight_top hδ0 hδ1 rfl

 theorem iIntegerFaceTangent_interface (j : Fin 48) :
    iIntegerFaceTangent (iInterfaceFaceIndex j)=iInterfaceTangent j := by
  unfold iIntegerFaceTangent
  rw [(iIntegerFace_interface_indices j).1]
  rfl

 theorem iIntegerFaceHeight_brackets_axis_parameter (j : Fin 49) (z : HorizontalLevel)
    (hstrip : (horizontalAxisParameter z : UnitSpace)∈parameterStrip j) :
    iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)≤(z : ℝ) ∧
      (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j) := by
  have hc := horizontalAxisParameter_cross z
  have h0 := congrArg (fun x : CrossSpace => x 0) hc
  have h1 := congrArg (fun x : CrossSpace => x 1) hc
  change (horizontalAxisParameter z : UnitSpace) 0=0 at h0
  change (horizontalAxisParameter z : UnitSpace) 1=0 at h1
  constructor
  · have hs := iMixedParameterHeight_secant (δ:=99/100) (by norm_num) (by norm_num)
      (x:=integerZeroParameter (iChildEntryFace j)) (y:=horizontalAxisParameter z) h0.symm h1.symm hstrip.2.2.1
    have hp : 0≤((99/100 : ℝ)/7)*((horizontalAxisParameter z : UnitSpace) 2-(j.val : ℝ)) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr hstrip.2.2.1)
    change ((99/100 : ℝ)/7)*((horizontalAxisParameter z : UnitSpace) 2-(j.val : ℝ))≤
      iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (horizontalAxisParameter z)-
        iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j) at hs
    rw [horizontalAxisParameter_height] at hs
    linarith only [hs,hp]
  · have ht : (horizontalAxisParameter z : UnitSpace) 2≤((iChildExitFace j).val : ℝ) := by
      simpa only [iChildExitFace,Nat.cast_add,Nat.cast_one] using hstrip.2.2.2
    have hs := iMixedParameterHeight_secant (δ:=99/100) (by norm_num) (by norm_num)
      (x:=horizontalAxisParameter z) (y:=integerZeroParameter (iChildExitFace j)) h0 h1 ht
    have hp : 0≤((99/100 : ℝ)/7)*(((iChildExitFace j).val : ℝ)-(horizontalAxisParameter z : UnitSpace) 2) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr ht)
    change ((99/100 : ℝ)/7)*(((iChildExitFace j).val : ℝ)-(horizontalAxisParameter z : UnitSpace) 2)≤
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-
        iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) (horizontalAxisParameter z) at hs
    rw [horizontalAxisParameter_height] at hs
    linarith only [hs,hp]

 theorem originalHorizontalHeight_regimes (r : ℝ) (z : HorizontalLevel) :
    (∃j : Fin 48,gridCoord (iInterfaceTangent j) 2=0 ∧
      |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iInterfaceFaceIndex j)|≤r/100) ∨
    (∃j : Fin 49,gridCoord (iIntegerFaceTangent (iChildEntryFace j)) 2=1 ∧
      |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)|≤r/100 ∧
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)≤(z : ℝ)) ∨
    (∃j : Fin 49,gridCoord (iIntegerFaceTangent (iChildExitFace j)) 2=1 ∧
      |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)|≤r/100 ∧
      (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)) ∨
    (∃j : Fin 49,iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildEntryFace j)+r/100≤(z : ℝ) ∧
      (z : ℝ)≤ iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iChildExitFace j)-r/100) := by
  by_cases hnear : ∃k : Fin 50,|(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) k|≤r/100
  · obtain ⟨k,hk⟩ := hnear
    rcases (source_i_integer_face_vertical k).1 with hv | hv
    · have hnot0 : k.val≠0 := by
        intro h
        have he : k=(0 : Fin 50) := Fin.ext h
        rw [he] at hv
        have hh := source_i_endpoint_faces_vertical.1
        omega
      have hnot49 : k.val≠49 := by
        intro h
        have he : k=(49 : Fin 50) := Fin.ext h
        rw [he] at hv
        have hh := source_i_endpoint_faces_vertical.2
        omega
      let j : Fin 48 := ⟨k.val-1,by omega⟩
      have he : iInterfaceFaceIndex j=k := by apply Fin.ext;dsimp [iInterfaceFaceIndex,j];omega
      have ht : gridCoord (iInterfaceTangent j) 2=0 := by
        rw [←iIntegerFaceTangent_interface,he]
        exact hv
      exact Or.inl ⟨j,ht,by rw [he];exact hk⟩
    · by_cases h0 : k.val=0
      · have he : iChildEntryFace (0 : Fin 49)=k := by apply Fin.ext;exact h0.symm
        refine Or.inr (Or.inl ⟨0,?_,?_,?_⟩)
        · rw [he];exact hv
        · rw [he];exact hk
        · rw [show iChildEntryFace (0 : Fin 49)=(0 : Fin 50) by rfl,iIntegerFaceHeight_bottom]
          exact z.property.1
      · by_cases h49 : k.val=49
        · have he : iChildExitFace (48 : Fin 49)=k := by apply Fin.ext;exact h49.symm
          refine Or.inr (Or.inr (Or.inl ⟨48,?_,?_,?_⟩))
          · rw [he];exact hv
          · rw [he];exact hk
          · rw [show iChildExitFace (48 : Fin 49)=(49 : Fin 50) by rfl,iIntegerFaceHeight_top]
            exact z.property.2
        · rcases le_total (iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) k) (z : ℝ) with hs | hs
          · let j : Fin 49 := ⟨k.val,by omega⟩
            have he : iChildEntryFace j=k := by apply Fin.ext;rfl
            exact Or.inr (Or.inl ⟨j,by rw [he];exact hv,by rw [he];exact hk,by rw [he];exact hs⟩)
          · let j : Fin 49 := ⟨k.val-1,by omega⟩
            have he : iChildExitFace j=k := by apply Fin.ext;dsimp [iChildExitFace,j];omega
            exact Or.inr (Or.inr (Or.inl ⟨j,by rw [he];exact hv,by rw [he];exact hk,by rw [he];exact hs⟩))
  · have hcover : (horizontalAxisParameter z : UnitSpace)∈⋃j : Fin 49,parameterStrip j := by
      rw [parameterCylinder_cover]
      exact (horizontalAxisParameter z).property
    obtain ⟨j,hj⟩ := mem_iUnion.mp hcover
    have hb := iIntegerFaceHeight_brackets_axis_parameter j z hj
    have hn (k : Fin 50) : r/100< |(z : ℝ)-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) k| :=
      lt_of_not_ge (fun h => hnear ⟨k,h⟩)
    have hl := hn (iChildEntryFace j)
    have hu := hn (iChildExitFace j)
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1)] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2)] at hu
    exact Or.inr (Or.inr (Or.inr ⟨j,by linarith only [hl],by linarith only [hu]⟩))

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_endpoint_faces_vertical
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_bottom
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_top
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceTangent_interface
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_brackets_axis_parameter
#print axioms RicciVerification.Grushin.Wu.originalHorizontalHeight_regimes
