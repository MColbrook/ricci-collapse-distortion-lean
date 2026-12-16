module

public import RicciVerification.GrushinHomeomorphFamilyTotalSpace
public import RicciVerification.GrushinInterpolatedHeightHomeomorph

/-! The ACTUAL source-to-physical height change as a genuine homeomorphism
of the full radial/angular/height parameter space. It preserves the angular
and radial labels; source height and physical height are not identified. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellHeightHomeomorph

 def iShellHeightTotalHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜ
      ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :=
    homeomorphFamilyTotalSpace (iShellHeightHomeomorph hη0 hη)
      (iShellHeightHomeomorph_joint_lipschitz hη0 hη).continuous
      (iShellHeightHomeomorph_inverse_joint_lipschitz hη0 hη).continuous

 theorem iShellHeightTotalHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iShellHeightTotalHomeomorph hη0 hη a=
      (a.1,iShellInterpolatedLevel hη0 hη a.1.1 a.2 a.1.2) := by
  unfold iShellHeightTotalHomeomorph
  rw [homeomorphFamilyTotalSpace_apply,iShellHeightHomeomorph_apply]

 theorem iShellHeightTotalHomeomorph_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 50000 (iShellHeightTotalHomeomorph hη0 hη) := by
  have h := homeomorphFamilyTotalSpace_lipschitz (iShellHeightHomeomorph hη0 hη)
    (iShellHeightHomeomorph_joint_lipschitz hη0 hη).continuous
    (iShellHeightHomeomorph_inverse_joint_lipschitz hη0 hη).continuous
    (iShellHeightHomeomorph_joint_lipschitz hη0 hη)
  simpa only [iShellHeightTotalHomeomorph,max_eq_right (by norm_num : (1 : NNReal)≤50000)] using h

 theorem iShellHeightTotalHomeomorph_inverse_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 100002 (iShellHeightTotalHomeomorph hη0 hη).symm := by
  have h := homeomorphFamilyTotalSpace_inverse_lipschitz (iShellHeightHomeomorph hη0 hη)
    (iShellHeightHomeomorph_joint_lipschitz hη0 hη).continuous
    (iShellHeightHomeomorph_inverse_joint_lipschitz hη0 hη).continuous
    (iShellHeightHomeomorph_inverse_joint_lipschitz hη0 hη)
  simpa only [iShellHeightTotalHomeomorph,max_eq_right (by norm_num : (1 : NNReal)≤100002)] using h

 theorem iShellHeightTotalHomeomorph_inner {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellHeightTotalHomeomorph hη0 hη ((⟨0,by norm_num⟩,θ),z)=
      ((⟨0,by norm_num⟩,θ),iSourceBoundaryLevel hη0 hη z θ) := by
  rw [iShellHeightTotalHomeomorph_apply,iShellInterpolatedLevel_inner]

 theorem iShellHeightTotalHomeomorph_outer {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellHeightTotalHomeomorph hη0 hη ((⟨1,by norm_num⟩,θ),z)=((⟨1,by norm_num⟩,θ),z) := by
  rw [iShellHeightTotalHomeomorph_apply,iShellInterpolatedLevel_outer]

 theorem iShellHeightTotalHomeomorph_zero {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    iShellHeightTotalHomeomorph hη0 hη (a,⟨0,by norm_num⟩)=(a,⟨0,by norm_num⟩) := by
  rw [iShellHeightTotalHomeomorph_apply,iShellInterpolatedLevel_zero hη0 hη a]

 theorem iShellHeightTotalHomeomorph_top {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    iShellHeightTotalHomeomorph hη0 hη (a,⟨7,by norm_num⟩)=(a,⟨7,by norm_num⟩) := by
  rw [iShellHeightTotalHomeomorph_apply,iShellInterpolatedLevel_top hη0 hη a]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_outer
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_zero
#print axioms RicciVerification.Grushin.Wu.iShellHeightTotalHomeomorph_top
