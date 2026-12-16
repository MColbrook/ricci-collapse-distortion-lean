module

public import RicciVerification.GrushinRelativeAngularFamily
public import RicciVerification.GrushinReflectedHeightEndpoints

/-! A genuine contraction of the actual relative angular marking, with
uniform joint bounds for each map and its actual inverse. At time zero
the folded index is handled by the proved MAP-LEVEL reflection identity.
The entire closed end stubs stay fixed throughout the contraction.
This still does not construct the physical complementary shell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iRelativeAngularHomeomorph

 def iRelativeAngularContraction {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (s : AngularContractionTime) (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜsphere (0 : CrossSpace) 1 :=
    iRelativeAngularHomeomorph hη0 hη (reflectedHeightIndex s z)

 theorem iRelativeAngularContraction_zero {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) :
    iRelativeAngularContraction hη0 hη ⟨0,by norm_num⟩ z=iRelativeAngularHomeomorph hη0 hη z := by
  unfold iRelativeAngularContraction
  rcases reflectedHeightIndex_zero_cases z with h | h
  · rw [h]
  · rw [h,iRelativeAngularHomeomorph_reflection]

 theorem iRelativeAngularContraction_one {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) :
    iRelativeAngularContraction hη0 hη ⟨1,by norm_num⟩ z=Homeomorph.refl _ := by
  unfold iRelativeAngularContraction
  rw [reflectedHeightIndex_one]
  apply iRelativeAngularHomeomorph_stub
  left
  norm_num [iOriginalStubPhysicalHeight]

 theorem iRelativeAngularContraction_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (s : AngularContractionTime) (z : HorizontalLevel) :
    iRelativeAngularContraction hη0 hη s (horizontalLevelReflection z)=iRelativeAngularContraction hη0 hη s z := by
  unfold iRelativeAngularContraction
  rw [reflectedHeightIndex_reflection]

 theorem iRelativeAngularContraction_stub {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (s : AngularContractionTime) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    iRelativeAngularContraction hη0 hη s z=Homeomorph.refl _ := by
  exact iRelativeAngularHomeomorph_stub hη0 hη _ (Or.inl (reflectedHeightIndex_stub s z hz))

 theorem reflectedHeightIndex_pair_lipschitz : LipschitzWith 8
    (fun p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1 =>
      (reflectedHeightIndex p.1.1 p.1.2,p.2)) := by
  have hf : LipschitzWith 8
      (fun p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1 =>
        reflectedHeightIndex p.1.1 p.1.2) := by
    simpa only [mul_one,Function.comp_def] using reflectedHeightIndex_joint_lipschitz.comp LipschitzWith.prod_fst
  have hs : LipschitzWith 8
      (@Prod.snd (AngularContractionTime×HorizontalLevel) (sphere (0 : CrossSpace) 1)) :=
    LipschitzWith.prod_snd.weaken (by norm_num)
  simpa only [max_self] using hf.prodMk hs

 theorem iRelativeAngularContraction_bilateral_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃C : NNReal,1≤C ∧
      LipschitzWith C (fun p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1 =>
        iRelativeAngularContraction hη0 hη p.1.1 p.1.2 p.2) ∧
      LipschitzWith C (fun p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1 =>
        (iRelativeAngularContraction hη0 hη p.1.1 p.1.2).symm p.2) := by
  obtain ⟨M,hM,hf,hi⟩ := iRelativeAngularHomeomorph_bilateral_joint_lipschitz hη0 hη
  refine ⟨M*8,one_le_mul_of_one_le_of_one_le hM (by norm_num),?_,?_⟩
  · simpa only [iRelativeAngularContraction,Function.comp_def] using hf.comp reflectedHeightIndex_pair_lipschitz
  · simpa only [iRelativeAngularContraction,Function.comp_def] using hi.comp reflectedHeightIndex_pair_lipschitz

 theorem iRelativeAngularContraction_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    Continuous (fun p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1 =>
      iRelativeAngularContraction hη0 hη p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1 =>
      (iRelativeAngularContraction hη0 hη p.1.1 p.1.2).symm p.2) := by
  obtain ⟨C,hC,hf,hi⟩ := iRelativeAngularContraction_bilateral_joint_lipschitz hη0 hη
  exact ⟨hf.continuous,hi.continuous⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction_zero
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction_one
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction_reflection
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction_stub
#print axioms RicciVerification.Grushin.Wu.reflectedHeightIndex_pair_lipschitz
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction_bilateral_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularContraction_joint_continuous
