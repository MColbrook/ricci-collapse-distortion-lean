module

public import RicciVerification.GrushinShellAuxiliaryOnShell

/-! Return to the ORIGINAL target tube by applying the ACTUAL inverse
ambient auxiliary: H99 inverse first, then C_eps inverse. The result is a
genuine bilipschitz map onto closure(I parent minus original iThickCore),
with exact original kappa inner marking. The source remains the parameter
product pending the original annulus and cap compatibility construction. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellClosedPhysicalHomeomorph iShellAuxiliaryOnShellHomeomorph
  iShellAuxiliaryAmbient iShellMarkedPhysicalPoint

 def iShellOriginalTargetHomeomorph :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜclosure (iBlock\iThickCore) :=
    iShellClosedPhysicalHomeomorph.trans iShellAuxiliaryOnShellHomeomorph.symm

 theorem iShellOriginalTargetHomeomorph_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellOriginalTargetHomeomorph a : UnitSpace)=iShellAuxiliaryAmbient.symm (iShellMarkedPhysicalPoint a) := by
  unfold iShellOriginalTargetHomeomorph
  rw [Homeomorph.trans_apply,iShellAuxiliaryOnShellHomeomorph_symm_apply,iShellClosedPhysicalHomeomorph_apply]

 theorem iShellOriginalTargetHomeomorph_bilateral_lipschitz :
    ∃D : NNReal,1≤D ∧ LipschitzWith D iShellOriginalTargetHomeomorph ∧
      LipschitzWith D iShellOriginalTargetHomeomorph.symm := by
  obtain ⟨K,_hK,hf,hi⟩ := iShellClosedPhysicalHomeomorph_bilateral_lipschitz
  let P : NNReal := (taperedAmbientNN iShellTaperEpsilon_bounds.1*12773)*K
  let Q : NNReal := K*(258*taperedAmbientNN iShellTaperEpsilon_bounds.1)
  let D : NNReal := max 1 (max P Q)
  have hP : P≤D := (le_max_left P Q).trans (le_max_right 1 (max P Q))
  have hQ : Q≤D := (le_max_right P Q).trans (le_max_right 1 (max P Q))
  have hforward : LipschitzWith P
      (fun p => iShellAuxiliaryOnShellHomeomorph.symm (iShellClosedPhysicalHomeomorph p)) := by
    simpa only [P,Function.comp_def] using iShellAuxiliaryOnShellHomeomorph_symm_lipschitz.comp hf
  have hinverse : LipschitzWith Q
      (fun q => iShellClosedPhysicalHomeomorph.symm (iShellAuxiliaryOnShellHomeomorph q)) := by
    simpa only [Q,Function.comp_def] using hi.comp iShellAuxiliaryOnShellHomeomorph_lipschitz
  refine ⟨D,le_max_left 1 (max P Q),?_,?_⟩
  · unfold iShellOriginalTargetHomeomorph
    change LipschitzWith D
      (fun p => iShellAuxiliaryOnShellHomeomorph.symm (iShellClosedPhysicalHomeomorph p))
    exact hforward.weaken hP
  · unfold iShellOriginalTargetHomeomorph
    change LipschitzWith D
      (fun q => iShellClosedPhysicalHomeomorph.symm (iShellAuxiliaryOnShellHomeomorph q))
    exact hinverse.weaken hQ

 theorem iShellOriginalTargetHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellOriginalTargetHomeomorph ((⟨0,by norm_num⟩,θ),z) : UnitSpace)=
      (iClosedStripSystem.gluedHomeomorph
        (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace) := by
  rw [iShellOriginalTargetHomeomorph_apply,iShellMarkedPhysicalPoint_inner,
    ←iShellAuxiliaryAmbient_apply,Homeomorph.symm_apply_apply]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellOriginalTargetHomeomorph_inner
