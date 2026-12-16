module

public import RicciVerification.GrushinShellSourceSquareCylinderBounds
public import RicciVerification.GrushinShellOriginalTargetBoundary

/-! A genuine bilipschitz homeomorphism from the ENTIRE ORIGINAL straight
square source annulus cylinder onto the LITERAL closed complement of the
ORIGINAL 49-piece target tube. The two radial boundary markings are exact.
End-cap annulus compatibility is a separate obligation. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellSourceSquareCylinderHomeomorph iShellOriginalTargetHomeomorph

 def iFiniteSquareShellHomeomorph : squareAnnulusCylinder≃ₜclosure (iBlock\iThickCore) :=
    iShellSourceSquareCylinderHomeomorph.symm.trans iShellOriginalTargetHomeomorph

 theorem iFiniteSquareShellHomeomorph_parameter_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iFiniteSquareShellHomeomorph (iShellSourceSquareCylinderHomeomorph a)=iShellOriginalTargetHomeomorph a := by
  unfold iFiniteSquareShellHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]

 theorem iFiniteSquareShellHomeomorph_bilateral_lipschitz :
    ∃K : NNReal,1≤K ∧ LipschitzWith K iFiniteSquareShellHomeomorph ∧
      LipschitzWith K iFiniteSquareShellHomeomorph.symm := by
  obtain ⟨D,_hD,hf,hi⟩ := iShellOriginalTargetHomeomorph_bilateral_lipschitz
  let P : NNReal := D*5
  let Q : NNReal := 31*D
  let K : NNReal := max 1 (max P Q)
  have hP : P≤K := (le_max_left P Q).trans (le_max_right 1 (max P Q))
  have hQ : Q≤K := (le_max_right P Q).trans (le_max_right 1 (max P Q))
  have hforward : LipschitzWith P
      (fun p => iShellOriginalTargetHomeomorph (iShellSourceSquareCylinderHomeomorph.symm p)) := by
    simpa only [P,Function.comp_def] using hf.comp iShellSourceSquareCylinderHomeomorph_inverse_lipschitz
  have hinverse : LipschitzWith Q
      (fun q => iShellSourceSquareCylinderHomeomorph (iShellOriginalTargetHomeomorph.symm q)) := by
    simpa only [Q,Function.comp_def] using iShellSourceSquareCylinderHomeomorph_lipschitz.comp hi
  refine ⟨K,le_max_left 1 (max P Q),?_,?_⟩
  · unfold iFiniteSquareShellHomeomorph
    change LipschitzWith K (fun p => iShellOriginalTargetHomeomorph (iShellSourceSquareCylinderHomeomorph.symm p))
    exact hforward.weaken hP
  · unfold iFiniteSquareShellHomeomorph
    change LipschitzWith K (fun q => iShellSourceSquareCylinderHomeomorph (iShellOriginalTargetHomeomorph.symm q))
    exact hinverse.weaken hQ

 theorem iShellSourceSquareCylinderHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellSourceSquareCylinderHomeomorph ((⟨0,by norm_num⟩,θ),z) : UnitSpace)=
      joinCrossHeight ((3/7 : ℝ) • unitSquareDirection θ) (z : ℝ) := by
  rw [iShellSourceSquareCylinderHomeomorph_apply]
  unfold iShellSourceSquareCylinderPoint iShellSourceSquarePoint iShellSourceSquareRadius
  norm_num

 theorem iShellSourceSquareCylinderHomeomorph_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellSourceSquareCylinderHomeomorph ((⟨1,by norm_num⟩,θ),z) : UnitSpace)=
      joinCrossHeight ((3 : ℝ) • unitSquareDirection θ) (z : ℝ) := by
  rw [iShellSourceSquareCylinderHomeomorph_apply]
  unfold iShellSourceSquareCylinderPoint iShellSourceSquarePoint iShellSourceSquareRadius
  norm_num

 theorem iFiniteSquareShellHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iFiniteSquareShellHomeomorph (iShellSourceSquareCylinderHomeomorph ((⟨0,by norm_num⟩,θ),z)) : UnitSpace)=
      (iClosedStripSystem.gluedHomeomorph
        (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace) := by
  rw [iFiniteSquareShellHomeomorph_parameter_apply,iShellOriginalTargetHomeomorph_inner]

 theorem iFiniteSquareShellHomeomorph_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iFiniteSquareShellHomeomorph (iShellSourceSquareCylinderHomeomorph ((⟨1,by norm_num⟩,θ),z)) : UnitSpace)=
      (iShellSourceSquareCylinderHomeomorph ((⟨1,by norm_num⟩,θ),z) : UnitSpace) := by
  rw [iFiniteSquareShellHomeomorph_parameter_apply,iShellOriginalTargetHomeomorph_outer,
    iShellSourceSquareCylinderHomeomorph_outer]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph
#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_parameter_apply
#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderHomeomorph_outer
#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_outer
