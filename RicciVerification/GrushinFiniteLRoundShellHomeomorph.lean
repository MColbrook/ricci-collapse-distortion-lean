module

public import RicciVerification.GrushinLOriginalShellTransfer
public import RicciVerification.GrushinFiniteRoundShellMarking

/-! The finite ORIGINAL L building block: a genuine bilipschitz
homeomorphism from the original round annulus (inner radius1/49) onto the
literal original L tube complement. Exact inner labels retain the pi/4
corner rotation and ORIGINAL strip time. No infinite embedding is claimed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lOriginalShellTransferHomeomorph
  lMarkedParentHomeomorph

 def lFiniteRoundShellHomeomorph : roundAnnulusCylinder≃ₜclosure (lBlock\lThickCore) :=
    iFiniteRoundShellHomeomorph.trans lOriginalShellTransferHomeomorph

 theorem lFiniteRoundShellHomeomorph_apply (q : roundAnnulusCylinder) :
    lFiniteRoundShellHomeomorph q=lOriginalShellTransferHomeomorph (iFiniteRoundShellHomeomorph q) := rfl

 theorem lFiniteRoundShellHomeomorph_bilateral_lipschitz :
    ∃C : NNReal,1≤C ∧ LipschitzWith C lFiniteRoundShellHomeomorph ∧
      LipschitzWith C lFiniteRoundShellHomeomorph.symm := by
  obtain ⟨K,_hK,hf,hi⟩ := iFiniteRoundShellHomeomorph_bilateral_lipschitz
  let P : NNReal := 200000*K
  let Q : NNReal := K*848000000
  let C : NNReal := max 1 (max P Q)
  have hP : P≤C := (le_max_left P Q).trans (le_max_right 1 (max P Q))
  have hQ : Q≤C := (le_max_right P Q).trans (le_max_right 1 (max P Q))
  have hforward : LipschitzWith P
      (fun p => lOriginalShellTransferHomeomorph (iFiniteRoundShellHomeomorph p)) := by
    simpa only [P,Function.comp_def] using lOriginalShellTransferHomeomorph_lipschitz.comp hf
  have hinverse : LipschitzWith Q
      (fun q => iFiniteRoundShellHomeomorph.symm (lOriginalShellTransferHomeomorph.symm q)) := by
    simpa only [Q,Function.comp_def] using hi.comp lOriginalShellTransferHomeomorph_inverse_lipschitz
  refine ⟨C,le_max_left 1 (max P Q),?_,?_⟩
  · unfold lFiniteRoundShellHomeomorph
    change LipschitzWith C (fun p => lOriginalShellTransferHomeomorph (iFiniteRoundShellHomeomorph p))
    exact hforward.weaken hP
  · unfold lFiniteRoundShellHomeomorph
    change LipschitzWith C (fun q => iFiniteRoundShellHomeomorph.symm (lOriginalShellTransferHomeomorph.symm q))
    exact hinverse.weaken hQ

 theorem lFiniteRoundShellHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (lFiniteRoundShellHomeomorph (iRoundShellSourceParameter ((⟨0,by norm_num⟩,θ),z)) : UnitSpace)=
      (lClosedStripSystem.gluedHomeomorph
        (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z (iRoundShellCornerDirection θ)) : UnitSpace) := by
  rw [lFiniteRoundShellHomeomorph_apply,lOriginalShellTransferHomeomorph_apply]
  have he : (iParentClosedShellConversion.symm
      (iFiniteRoundShellHomeomorph (iRoundShellSourceParameter ((⟨0,by norm_num⟩,θ),z)))).val=
      iOriginalCoreParentPoint
        (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z (iRoundShellCornerDirection θ)) := by
    apply Subtype.ext
    change (iFiniteRoundShellHomeomorph (iRoundShellSourceParameter ((⟨0,by norm_num⟩,θ),z)) : UnitSpace)=_
    exact iFiniteRoundShellHomeomorph_inner z θ
  rw [he,lMarkedParentHomeomorph_original_core]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_inner
