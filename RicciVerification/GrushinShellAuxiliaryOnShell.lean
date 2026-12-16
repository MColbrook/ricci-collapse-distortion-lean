module

public import RicciVerification.GrushinShellAuxiliaryBounds

/-! Restrict the ACTUAL auxiliary ambient homeomorphism to the ORIGINAL
closed tube complement. Canonical Homeomorph.image and setCongr retain the
actual ambient action and inverse. Both inherited Euclidean metric bounds
come from the proved global maps, not an assumed shell correspondence. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellAuxiliaryAmbient

 def iShellAuxiliaryOnShellHomeomorph : closure (iBlock\iThickCore)≃ₜ
    closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) :=
    (iShellAuxiliaryAmbient.image (closure (iBlock\iThickCore))).trans
      (Homeomorph.setCongr iShellAuxiliaryAmbient_image_closedComplement)

 theorem iShellAuxiliaryOnShellHomeomorph_apply (q : closure (iBlock\iThickCore)) :
    (iShellAuxiliaryOnShellHomeomorph q : UnitSpace)=iShellAuxiliaryAmbient (q : UnitSpace) := by
  unfold iShellAuxiliaryOnShellHomeomorph
  rw [Homeomorph.trans_apply]
  rfl

 theorem iShellAuxiliaryOnShellHomeomorph_symm_apply
    (q : closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2)) :
    (iShellAuxiliaryOnShellHomeomorph.symm q : UnitSpace)=iShellAuxiliaryAmbient.symm (q : UnitSpace) := by
  have h := congrArg (fun p : closure (iBlock\iActualTaperedDeformedTube
      iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) => (p : UnitSpace))
    (iShellAuxiliaryOnShellHomeomorph.apply_symm_apply q)
  rw [iShellAuxiliaryOnShellHomeomorph_apply] at h
  have he := congrArg iShellAuxiliaryAmbient.symm h
  rwa [Homeomorph.symm_apply_apply] at he

 theorem iShellAuxiliaryOnShellHomeomorph_lipschitz :
    LipschitzWith (258*taperedAmbientNN iShellTaperEpsilon_bounds.1) iShellAuxiliaryOnShellHomeomorph := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (iShellAuxiliaryOnShellHomeomorph x : UnitSpace) (iShellAuxiliaryOnShellHomeomorph y : UnitSpace)≤
    ((258*taperedAmbientNN iShellTaperEpsilon_bounds.1 : NNReal) : ℝ)*dist (x : UnitSpace) (y : UnitSpace)
  rw [iShellAuxiliaryOnShellHomeomorph_apply,iShellAuxiliaryOnShellHomeomorph_apply]
  exact iShellAuxiliaryAmbient_lipschitz.dist_le_mul (x : UnitSpace) (y : UnitSpace)

 theorem iShellAuxiliaryOnShellHomeomorph_symm_lipschitz :
    LipschitzWith (taperedAmbientNN iShellTaperEpsilon_bounds.1*12773) iShellAuxiliaryOnShellHomeomorph.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (iShellAuxiliaryOnShellHomeomorph.symm x : UnitSpace) (iShellAuxiliaryOnShellHomeomorph.symm y : UnitSpace)≤
    ((taperedAmbientNN iShellTaperEpsilon_bounds.1*12773 : NNReal) : ℝ)*dist (x : UnitSpace) (y : UnitSpace)
  rw [iShellAuxiliaryOnShellHomeomorph_symm_apply,iShellAuxiliaryOnShellHomeomorph_symm_apply]
  exact iShellAuxiliaryAmbient_symm_lipschitz.dist_le_mul (x : UnitSpace) (y : UnitSpace)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryOnShellHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryOnShellHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryOnShellHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryOnShellHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryOnShellHomeomorph_symm_lipschitz
