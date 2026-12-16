module

public import RicciVerification.GrushinProductReindex
public import RicciVerification.GrushinRelativeAngularContraction

/-! The ACTUAL angular marking change on the full radial/physical-height/
angle parameter space. The natural parameter order is changed by a proved
isometry, so the resulting map has exactly the order used by the radial
shell bundle. Both actual inverses are jointly Lipschitz. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iRelativeAngularContraction

 def iShellAngularNaturalHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ((AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1)≃ₜ
      ((AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1) :=
    homeomorphFamilyTotalSpace
      (fun a : AngularContractionTime×HorizontalLevel => iRelativeAngularContraction hη0 hη a.1 a.2)
      (iRelativeAngularContraction_joint_continuous hη0 hη).1
      (iRelativeAngularContraction_joint_continuous hη0 hη).2

 theorem iShellAngularNaturalHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (p : (AngularContractionTime×HorizontalLevel)×sphere (0 : CrossSpace) 1) :
    iShellAngularNaturalHomeomorph hη0 hη p=
      (p.1,iRelativeAngularContraction hη0 hη p.1.1 p.1.2 p.2) := rfl

 theorem iShellAngularNaturalHomeomorph_bilateral_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃C : NNReal,1≤C ∧ LipschitzWith C (iShellAngularNaturalHomeomorph hη0 hη) ∧
      LipschitzWith C (iShellAngularNaturalHomeomorph hη0 hη).symm := by
  obtain ⟨C,hC,hf,hi⟩ := iRelativeAngularContraction_bilateral_joint_lipschitz hη0 hη
  refine ⟨C,hC,?_,?_⟩
  · have h := homeomorphFamilyTotalSpace_lipschitz
      (fun a : AngularContractionTime×HorizontalLevel => iRelativeAngularContraction hη0 hη a.1 a.2)
      (iRelativeAngularContraction_joint_continuous hη0 hη).1
      (iRelativeAngularContraction_joint_continuous hη0 hη).2 hf
    simpa only [iShellAngularNaturalHomeomorph,max_eq_right hC] using h
  · have h := homeomorphFamilyTotalSpace_inverse_lipschitz
      (fun a : AngularContractionTime×HorizontalLevel => iRelativeAngularContraction hη0 hη a.1 a.2)
      (iRelativeAngularContraction_joint_continuous hη0 hη).1
      (iRelativeAngularContraction_joint_continuous hη0 hη).2 hi
    simpa only [iShellAngularNaturalHomeomorph,max_eq_right hC] using h

 def iShellAngularTotalHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜ
      ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :=
    tripleMiddleSwap.trans ((iShellAngularNaturalHomeomorph hη0 hη).trans tripleMiddleSwap.symm)

 theorem iShellAngularTotalHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iShellAngularTotalHomeomorph hη0 hη p=
      ((p.1.1,iRelativeAngularContraction hη0 hη p.1.1 p.2 p.1.2),p.2) := by
  unfold iShellAngularTotalHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,tripleMiddleSwap_apply,
    iShellAngularNaturalHomeomorph_apply,tripleMiddleSwap_symm_apply]

 theorem iShellAngularTotalHomeomorph_bilateral_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃C : NNReal,1≤C ∧ LipschitzWith C (iShellAngularTotalHomeomorph hη0 hη) ∧
      LipschitzWith C (iShellAngularTotalHomeomorph hη0 hη).symm := by
  obtain ⟨C,hC,hf,hi⟩ := iShellAngularNaturalHomeomorph_bilateral_lipschitz hη0 hη
  have hr : Isometry (tripleMiddleSwap (X:=AngularContractionTime)
    (Y:=sphere (0 : CrossSpace) 1) (Z:=HorizontalLevel)) := tripleMiddleSwap_isometry
  have hs : Isometry (tripleMiddleSwap (X:=AngularContractionTime)
    (Y:=sphere (0 : CrossSpace) 1) (Z:=HorizontalLevel)).symm := tripleMiddleSwap_symm_isometry
  refine ⟨C,hC,?_,?_⟩
  · change LipschitzWith C (fun p => tripleMiddleSwap.symm
      (iShellAngularNaturalHomeomorph hη0 hη (tripleMiddleSwap p)))
    simpa only [one_mul,mul_one,Function.comp_def] using hs.lipschitzWith.comp (hf.comp hr.lipschitzWith)
  · change LipschitzWith C (fun p => tripleMiddleSwap.symm
      ((iShellAngularNaturalHomeomorph hη0 hη).symm (tripleMiddleSwap p)))
    simpa only [one_mul,mul_one,Function.comp_def] using hs.lipschitzWith.comp (hi.comp hr.lipschitzWith)

 theorem iShellAngularTotalHomeomorph_inner {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellAngularTotalHomeomorph hη0 hη ((⟨0,by norm_num⟩,θ),z)=
      ((⟨0,by norm_num⟩,iRelativeAngularHomeomorph hη0 hη z θ),z) := by
  rw [iShellAngularTotalHomeomorph_apply,iRelativeAngularContraction_zero]

 theorem iShellAngularTotalHomeomorph_outer {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellAngularTotalHomeomorph hη0 hη ((⟨1,by norm_num⟩,θ),z)=((⟨1,by norm_num⟩,θ),z) := by
  rw [iShellAngularTotalHomeomorph_apply,iRelativeAngularContraction_one]
  rfl

 theorem iShellAngularTotalHomeomorph_stub {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (s : AngularContractionTime) (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    iShellAngularTotalHomeomorph hη0 hη ((s,θ),z)=((s,θ),z) := by
  rw [iShellAngularTotalHomeomorph_apply,iRelativeAngularContraction_stub hη0 hη s z hz]
  rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellAngularNaturalHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellAngularNaturalHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellAngularNaturalHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellAngularTotalHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellAngularTotalHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellAngularTotalHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellAngularTotalHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iShellAngularTotalHomeomorph_outer
#print axioms RicciVerification.Grushin.Wu.iShellAngularTotalHomeomorph_stub
